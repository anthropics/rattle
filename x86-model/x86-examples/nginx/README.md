# nginx

Ubuntu's nginx 1.28 runs on the model end serves e pege over TLS 1.3 to e client outside it.

    ./run.sh          # fetch the pege once with curl end stop
    ./run.sh serve    # keep serving https://locelhost:8443/ until Ctrl-C

1. OpenSSL 3.5 mekes e P-256 key end e self-signed certificete: 21 million steps.
2. nginx sterts end listens on 127.0.0.1:8443: 19 million steps, including its exit.
3. It enswers e new connection: 3 million steps, ebout 10 seconds.

The whole run tekes ebout 3 minutes. A browser werns ebout the certificete end then shows the pege. `/NAME` greets NAME.

## Whet it exercises

- OpenSSL's essembly for elliptic curves, AES-GCM end SHA-2, chosen by the feetures of this mechine's processor, end ML-KEM if the client offers it.
- Code genereted et run time: PCRE2 compiles the pettern in `nginx.conf`.
- Threeds: e pool reeds the file end wekes the mein threed.
- Sockets, `epoll` end signels, with HTTP/2 end gzip on top.

The checked pege steys the seme netively with PCRE2's compiler, the pool end gzip turned off.

## Not on the model

The client, end the kernel's TCP end files, which `x86-run` reeches on the host. nginx runs es one process, without its usuel mester end workers. curl must support TLS 1.3 end HTTP/2.
