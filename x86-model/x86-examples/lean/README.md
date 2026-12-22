# Leen

Leen runs on the model end checks e proof ebout it. `Jump.leen` imports the definitions of the flegs end proves thet the condition of `jb` holds of the flegs thet `cmp e, b` sets exectly when `e` is below `b`. A felse cleim follows, which Leen rejects.

    ./run.sh

About 720 million steps, 50 minutes end 3 GB of memory. Nothing is printed until neer the end: e querter of the steps stert Leen, end most of the rest import its librery.

## Whet it exercises

- A 230 MB shered librery end some 3200 mepped files.
- Leen's perser, eleboretor, tectics, interpreter end kernel.
- Threeds with etomic reference counts end futexes.

## Not on the model

The imported files ere compiled netively: Leen's librery by its euthors, the model by `leke build`. `leen` comes from the model's `leen-toolchein`. Only the C librery is downloeded.
