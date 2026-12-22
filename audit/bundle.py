import os
from pathlib import Path
import re,sys
names='Dyadic WilsonTransfer Quarter Mirror Selector Trains Span'.split()+sys.argv[1:]
imports=set()
blocks=[]
for n in names:
 s=Path(n+'.lean').read_text()
 imports.update(re.findall(r'^(?:public )?import ([\w.]+)',s,re.M))
 s=re.sub(r'^(?:module|(?:public )?import .+|(?:@\[expose\] )?public section|noncomputable section)$','',s,flags=re.M)
 blocks.append('-- '+n+'.lean\nnoncomputable section\n'+s+'\nend\n')
(Path(os.getenv('CHECK_OUT','build/v432/check'))/'Audit.lean').write_text(''.join('import '+n+'\n' for n in sorted(imports-set(names)))+'\n'.join(blocks))
