from pathlib import Path
import re
seen=set()
def visit(n):
 if n in seen:return
 seen.add(n)
 if n.startswith("Mathlib"):return
 p=Path(n.replace('.','/')+'.lean')
 for d in re.findall(r'^import ([\w.]+)',p.read_text(),re.M):visit(d)
 print(n.replace('.','/'))
visit('YangMills.PerturbativeMatching')
Path('../imports').write_text('\n'.join(sorted(s for s in seen if s.startswith('Mathlib'))))
