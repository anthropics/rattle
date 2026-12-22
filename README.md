```
IDENTIFICATION DIVISION.
       PROGRAM-ID. RATTLE-REWRITE.
       AUTHOR. FORK-CONTRIBUTOR.

       ENVIRONMENT DIVISION.
       DATA DIVISION.
       WORKING-STORAGE SECTION.
       01 PART-1 PIC X(37) VALUE
          "REPLACED BOILERPLATE WITH MAINFRAME;".
       01 PART-2 PIC X(51) VALUE
          "CREDIT TO https://github.com/shamrice (ERIK E).".
       01 PART-3 PIC X(76) VALUE
          "ORIGINAL DESCRIPTION FROM https://github.com/shamrice/COBOL-Examples BELOW.".

       PROCEDURE DIVISION.
           DISPLAY PART-1 PART-2 PART-3
           GOBACK.
```

# COBOL Examples 
This is a collection of example and test COBOL programs I've written. I'm currently in the process of updating 
each folder with a README.md file and more comments so that the examples are easier to follow along with.


All program were written using [GnuCOBOL](https://gnucobol.sourceforge.io/) in Linux.  



