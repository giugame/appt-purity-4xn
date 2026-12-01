"""Generate integer tables and propositional support proofs. Run from any path.

The generator is outside the trusted base. Lean checks the geometric and
arithmetic conclusions from the four rows and the explicit list of rays.
"""
from functools import cache
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
dst=ROOT/'APPT'
cert=json.loads((ROOT/'data/phase3a_certificate.json').read_text())
cuts=cert['cut_matrix']
rs=[z+[sum(a*b for a,b in zip(z,c)) for c in cuts] for z in cert['reduced_rays']]
assert len(rs)==225 and all(min(z)>=0 for z in rs)

def save(name,lines):
    (dst/(name+'.lean')).write_text('\n'.join(lines)+'\n',encoding='utf8')

def coords(mask):
    return [i for i in range(20) if mask>>i&1]

masks=[sum(1<<i for i,z in enumerate(row) if z) for row in rs]
free={2**20-1}
for mask in sorted(masks,key=int.bit_count):
    new={i for i in free if i&mask!=mask}
    for i in free-new:
        new.update(i^(1<<j) for j in coords(mask))
    free=set()
    for i in sorted(new,key=lambda x:(-x.bit_count(),x)):
        if not any(i&s==i for s in free):
            free.add(i)
blocks=sorted((2**20-1-i for i in free),key=lambda x:(x.bit_count(),x))
assert len(blocks)==13
opts=['set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace APPT']
data=['import Std',*opts,'def rows : Array (Array Nat) := #[']
data += ['  #['+','.join(map(str,row))+']'+(',' if j<224 else '') for j,row in enumerate(rs)]
data+= [']','def entry (j : Fin 225) (i : Fin 20) : Nat := (rows[j.val]!)[i.val]!',
        'theorem dimensions : rows.size = 225 ∧ rows.all (fun r => r.size == 20) = true := by decide',
        'end APPT']
save('Data',data)
hits=['import APPT.Data',*opts,'structure Hits (P : Fin 20 → Prop) : Prop where']
for j,b in enumerate(blocks):
    hits+=['  h%d : '%j+' ∨ '.join('P %d'%i for i in coords(b))]
hits+=['def Covered (P : Fin 20 → Prop) := ∃ j : Fin 225, ∀ i, entry j i ≠ 0 → P i']
for j,mask in enumerate(masks):
    inds=coords(mask)
    hits+=['private theorem leaf%d {P : Fin 20 → Prop} '%j+
           ' '.join('(p%d : P %d)'%(i,i) for i in inds)+' : Covered P := by',
           '  refine ⟨%d, fun i hi => ?_⟩'%j,
           '  have h : ∀ i : Fin 20, entry %d i ≠ 0 → '%j+' ∨ '.join('i = %d'%i for i in inds)+' := by decide',
           '  rcases h i hi with '+' | '.join('rfl' for _ in inds)+' <;> assumption']
@cache
def visit(bits):
    match=next((j for j,mask in enumerate(masks) if bits&mask==mask),None)
    def using(mask):
        return ' '.join('p%d'%i for i in coords(mask))
    if match is not None:
        return 'leaf%d '%match+using(masks[match])
    j,b=next((j,b) for j,b in enumerate(blocks) if not b&bits)
    children=[visit(bits|1<<i) for i in coords(b)]
    name='node%d'%bits if bits else 'support_cover'
    hits.extend([('private ' if bits else '')+'theorem '+name+' {P : Fin 20 → Prop} (H : Hits P) '+
                 ' '.join('(p%d : P %d)'%(i,i) for i in coords(bits))+' : Covered P := by',
                 '  rcases H.h%d with '%j+' | '.join('p%d'%i for i in coords(b))])
    hits.extend('  · exact '+cmd for cmd in children)
    return name+' H '+using(bits)
visit(0)
save('Support',hits+['end APPT'])

base=['import APPT.Support','import Mathlib.Data.Real.Basic','import Mathlib.Data.Finset.Max',
      'import Mathlib.Tactic.FinCases','import Mathlib.Tactic.Linarith','import Mathlib.Tactic.Ring',
      'import Mathlib.Tactic.NormNum','import Mathlib.Tactic.Positivity',*opts,
      'abbrev V := Fin 20 → ℝ','abbrev Z := Fin 16 → ℝ',
      'def first {K : Type} (x : Fin 20 → K) (i : Fin 16) := x ⟨i.val, by omega⟩']
for j,c in enumerate(cuts):
    base+=['def L%d {K : Type} [Ring K] (z : Fin 16 → K) : K := '%j+
           ' + '.join('(%d) * z %d'%(a,i) for i,a in enumerate(c) if a)]
base+=['def Kernel {K : Type} [Ring K] (x : Fin 20 → K) : Prop := '+
       ' ∧ '.join('x %d = L%d (first x)'%(16+i,i) for i in range(4)),
       'def ray (j : Fin 225) (i : Fin 20) : ℝ := entry j i',
       'def iray (j : Fin 225) (i : Fin 20) : ℤ := entry j i',
       'instance (j : Fin 225) : Decidable (Kernel (iray j)) := by unfold Kernel; infer_instance',
       'theorem tables_valid : ∀ j : Fin 225, Kernel (iray j) := by decide',
       'theorem ray_valid (j : Fin 225) : Kernel (ray j) := by',
       '  have h := tables_valid j','  unfold Kernel at *',
       '  simp only [L0,L1,L2,L3,first,iray] at h','  simp only [L0,L1,L2,L3,first,ray]',
       '  exact_mod_cast h',
       'theorem ray_nonempty : ∀ j : Fin 225, ∃ i : Fin 20, 0 < entry j i := by decide',
       'theorem subtract_closed {x : V} (hx : Kernel x) (j : Fin 225) (t : ℝ) :',
       '    Kernel (fun i => x i - t * ray j i) := by',
       '  rcases hx with ⟨a,b,c,d⟩','  rcases ray_valid j with ⟨e,f,g,h⟩',
       '  refine ⟨?_,?_,?_,?_⟩']
for i,(a,b) in enumerate(zip('abcd','efgh')):
    base+=['  · change x %d - t * ray j %d = _'%(16+i,16+i),
           '    rw ['+a+','+b+']','    simp only [L%d,first]; ring'%i]
base+=['def extend (z : Z) (i : Fin 20) : ℝ :=',
       '  if h : i.val < 16 then z ⟨i.val,h⟩ else if i=16 then L0 z else if i=17 then L1 z else if i=18 then L2 z else L3 z',
       'theorem restrict_extend (z : Z) : first (extend z) = z := by',
       '  funext i; simp [first,extend,i.isLt]',
       'theorem extend_valid (z : Z) : Kernel (extend z) := by',
       '  unfold Kernel; rw [restrict_extend]; exact ⟨rfl,rfl,rfl,rfl⟩',
       'theorem feasible_hits (x : V) (hx : Kernel x) (hn : ∀ i, 0 ≤ x i)',
       '    (hp : 0 < '+' + '.join('x %d'%i for i in range(20))+') : Hits (fun i => 0 < x i) := by',
       '  rcases hx with ⟨a,b,c,d⟩',*['  change x %d = '%(16+j)+
       ' + '.join('(%d) * x %d'%(a,i) for i,a in enumerate(c) if a)+' at '+'abcd'[j] for j,c in enumerate(cuts)],
       '  constructor']
for b in blocks:
    base+=['  · apply Classical.byContradiction; intro bad','    push_neg at bad','    rcases bad with ⟨'+','.join('h%d'%i for i in coords(b))+'⟩',
           '    linarith only [hp,a,b,c,d,'+','.join('hn %d'%i for i in range(20))+','+
           ','.join('h%d'%i for i in coords(b))+']']
base+=['theorem positive_mass (x : V) (hn : ∀ i, 0 ≤ x i) (hz : x ≠ 0) :',
       '    0 < '+' + '.join('x %d'%i for i in range(20))+' := by',
       '  by_contra! h; apply hz; funext i; change x i = 0',
       '  fin_cases i',*['  · change x %d = 0; linarith only [h,'%j+','.join('hn %d'%i for i in range(20))+']' for j in range(20)],
       'end APPT']
save('Geometry',base)

stats=['import APPT.Data',*opts,
       'structure Stat where','  T : Int','  E : Int','  g : Int','  lo : Int',
       '  deriving DecidableEq, Inhabited, Repr',
       'def aggregates : Array Stat := #[']
for j,row in enumerate(rs):
    vals=[sum(row[i:16]) for i in range(16)]
    stats+=['  ⟨%d,%d,%d,%d⟩%s'%(sum(vals),sum(v*v for v in vals),row[5],sum(row[6:16]),',' if j<224 else '')]
stats+= [']','def stat (j : Fin 225) := aggregates[j.val]!',
         'def fromGaps (j : Fin 225) : Stat :=',
         '  let gaps := ((rows[j.val]!).toList.take 16).map Int.ofNat',
         '  let weights := (List.range 16).map fun i => (gaps.drop i).sum',
         '  ⟨weights.sum, (weights.map fun w => w*w).sum, gaps[5]!, (gaps.drop 6).sum⟩',
         'theorem stats_from_same_rays : ∀ j, stat j = fromGaps j := by decide',
         'theorem canonical_rows : ((rows[177]!).toList.take 16 = [2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]) ∧',
         '    ((rows[87]!).toList.take 16 = [0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,3]) := by decide',
         'end APPT']
save('Stats',stats)

modulus=next(t for t in range(225,100000) if len({m%t for m in masks})==225)
lookup=[225]*modulus
for j,m in enumerate(masks):
    lookup[m%modulus]=j
sep=['import APPT.Data','import Mathlib.Data.Finset.Card',
     'import Mathlib.Algebra.BigOperators.Group.Finset.Basic',*opts,
     'private def coords : Array (List (Fin 20)) := #['+','.join('['+','.join(map(str,coords(mask)))+']' for mask in masks)+']',
     'private def supp (j : Fin 225) := (coords[j.val]!).toFinset',
     'private def lookup : Array Nat := #['+','.join(map(str,lookup))+']',
     'private def key (s : Finset (Fin 20)) := (s.sum fun i => 2^i.val) % '+str(modulus),
     'private theorem left_inverse : ∀ j : Fin 225, lookup[key (supp j)]! = j.val := by decide',
     'private theorem repr_ok : ∀ (j : Fin 225) (i : Fin 20), i ∈ supp j ↔ 0<entry j i := by decide',
     'private theorem sizes : ∀ j : Fin 225, (supp j).card = if j=2 then 4 else 5 := by decide',
     'private theorem small : ∀ j : Fin 225, j≠2 → ¬supp 2 ⊆ supp j := by decide',
     'theorem separate_support (j k : Fin 225) (h : j≠k) :',
     '    ∃ i, 0 < entry j i ∧ entry k i=0 := by',
     '  by_contra! hn',
     '  have sub : supp j ⊆ supp k := fun i hi => (repr_ok k i).mpr (Nat.pos_of_ne_zero (hn i ((repr_ok j i).mp hi)))',
     '  by_cases w : j=2',
     '  · subst j; exact small k (Ne.symm h) sub',
     '  have cap : (supp k).card ≤ (supp j).card := by rw [sizes,sizes]; split <;> simp [w]',
     '  have eq := Finset.eq_of_subset_of_card_le sub cap',
     '  apply h; apply Fin.ext; rw [← left_inverse j,← left_inverse k,eq]',
     'theorem primitive : ∀ j : Fin 225, (((rows[j.val]!).toList.take 16).foldl Nat.gcd 0)=1 := by decide',
     'end APPT']
save('Primitive',sep)
