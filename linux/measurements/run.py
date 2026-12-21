"""Run an unprivileged benchmark on one CPU. Adjust only worker affinity and niceness."""
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip, hashlib, json, os, platform, subprocess, sys
import zipfile

def main(out,validation=False):
    out=out.resolve()
    assert not out.exists()
    here=Path(__file__).resolve().parent
    code=here.parents[1]/"experiments"
    assert os.getpriority(os.PRIO_PROCESS,0)==0
    config = gzip.open('/proc/config.gz','rb').read() if Path('/proc/config.gz').is_file() else b''
    flags=('CONFIG_HZ=', 'CONFIG_SCHED_HRTICK=', 'CONFIG_PREEMPT_NONE=', 'CONFIG_NO_HZ_FULL=',
           'CONFIG_FAIR_GROUP_SCHED=', 'CONFIG_SCHED_AUTOGROUP', 'CONFIG_SCHED_CORE', 'CONFIG_IRQ_TIME_ACCOUNTING')
    setup=dict(kernel=platform.release(),architecture=platform.machine(),
               config_sha256=hashlib.sha256(config).hexdigest() if config else None,
               config=[line for line in config.decode().splitlines() if any(key in line for key in flags)],
               cpus=sorted(os.sched_getaffinity(0)),duration_s=3,cutoff_ns=500_000_000,
               sampler_code=hashlib.sha256((code/'measure.py').read_bytes()).hexdigest(),
               worker_code=hashlib.sha256((code/'worker.c').read_bytes()).hexdigest())
    designs=[(32,0),(32,10),(32,15),(32,19),(8,19),(16,19)]
    if validation: designs=[(48,19),(48,0)]
    with TemporaryDirectory() as tmp, zipfile.ZipFile(out,'x',zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        subprocess.run(['gcc','-Wall','-O2','-std=c11',code/'worker.c','-o','worker'],cwd=tmp,check=True)
        z.writestr('setup.json',json.dumps(setup,indent=2))
        for r in range(6):
            j=r%len(designs)
            for n,nice in designs[j:]+designs[:j]:
                name=f'p{n}_nice{nice}_r{r+1}.json'
                print(name,flush=True)
                subprocess.run([sys.executable,code/'measure.py',name,str(n),str(nice),'3'],cwd=tmp,check=True)
                z.write(Path(tmp)/name,name)

if __name__=='__main__':
    main(Path(sys.argv[1]),"--validation" in sys.argv[2:])
