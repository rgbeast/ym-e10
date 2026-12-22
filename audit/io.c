#define _GNU_SOURCE
#include <dlfcn.h>
#include <sys/mman.h>
void *mmap(void *a,size_t len,int prot,int flags,int fd,off_t offset){
 void *(*real)(void*,size_t,int,int,int,off_t)=dlsym(RTLD_NEXT,"mmap");
 void *r=real(a,len,prot,flags,fd,offset);
 if(fd>=0 && !(prot&PROT_EXEC) && r!=MAP_FAILED) madvise(r,len,MADV_RANDOM);
 return r;
}
