# Independent reconstruction of the enclosure times

The program grows the toothpicks from an empty grid and records the first time each unit wall appears. A shared side between two cells has capacity equal to the appearance time of its wall, or one more than the last simulation stage if the side remains open. A path can still be followed after stage $n$ exactly when every side on it has capacity greater than $n$. The first enclosure time of a cell is therefore the maximum, over paths leading out of the simulated rectangle, of the minimum edge capacity on each path. The outer boundary of this rectangle stays clear of every generated toothpick, so one boundary cell represents the exterior.

The implementation computes these values by processing integer capacities from largest to smallest. It independently grows each toothpick only at an endpoint touched by a single existing toothpick. All simultaneous endpoints are counted before the new generation is selected. It then checks the claimed reflected and rotated birth-time maps, the two strip times at every included dyadic size, both axial symmetries, the full extent of the enclosed rectangle, and the two area counts. The algorithm makes no assumption about the shape of a bounded face.

```sh
c++ -std=c++20 -O3 -Wall -Wextra birth_times.cpp -o /tmp/toothpick-ages
/tmp/toothpick-ages 4096
```

Observed output:

```text
stage 4096 enclosed 16769024 odd 8384512 even 8384512 exact birth checks 4192254
```

This computation checks a finite set of stages. The proof for every power of two is the spatial induction in [the main argument](proof.md).
