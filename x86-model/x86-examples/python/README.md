# CPython and NumPy

    ./run.sh

CPython 3.14 runs `tour.py` on the model: threads, big integers, a loop that its JIT compiles to machine code, OpenSSL, zlib, a SQLite database on disk, a callback from C, and then NumPy with its vector code and LAPACK. The output stays the same natively without OpenSSL or NumPy's AVX code.
