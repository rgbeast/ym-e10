import json,subprocess,pathlib,concurrent.futures
def get(p):
 dest=pathlib.Path('mathlib' if p['name']=='mathlib' else 'mathlib/.lake/packages/'+p['name'])
 dest.mkdir(exist_ok=True,parents=True)
 path=p['url'].removesuffix('.git').split('github.com/')[1]
 url='https://codeload.github.com/'+path+'/tar.gz/'+p['rev']
 print(url,flush=True)
 subprocess.run(['curl','-fsSL','--retry','3',url,'-o',p['name']+'.tgz'],check=True)
 subprocess.run(['tar','-xzf',p['name']+'.tgz','-C',dest,'--strip-components=1'],check=True)
ps=json.load(open('lake-manifest.json'))['packages']
get(ps[-1])
with concurrent.futures.ThreadPoolExecutor(3) as ex:list(ex.map(get,ps[:-1]))
