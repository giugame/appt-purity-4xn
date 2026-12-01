"""Recompute every exact Python certificate and compare with the distributed data."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        for script,name in [('certify_phase3a','phase3a_certificate'),('theorem2','theorem2'),
                            ('theorem3','theorem3')]:
            output=work/(name+'.json')
            cmd=[sys.executable,'-B',str(ROOT/'python'/(script+'.py'))]
            if script!='certify_phase3a':
                cmd+=['--out',str(output)]
            subprocess.run(cmd,check=True,cwd=work)
            if json.loads(output.read_text())!=json.loads((ROOT/'data'/output.name).read_text()):
                raise ValueError(f'Distributed data differ from recomputation: {output.name}')
    print('PASS: all three regenerated certificates equal the distributed JSON.')


if __name__=='__main__':
    main()
