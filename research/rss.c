#include <sys/wait.h>
#include <sys/resource.h>
#include <stdio.h>
#include <unistd.h>
int main(int argc,char**argv){if(!fork()){execv(argv[1],argv+1);_exit(127);}int s;struct rusage r;wait4(-1,&s,0,&r);fprintf(stderr,"%ld\n",r.ru_maxrss);return s!=0;}
