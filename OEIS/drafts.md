# Draft OEIS sequences (NOT SUBMITTED)

Status of every entry below: **NOT SUBMITTED**. These are drafts of text. Nothing here has been sent to the OEIS, and the
OEIS editors decide whether an entry is accepted. Terms are those that the crate in this repository verifies (see each
"Verification" note); the completeness of a list of sets, where it is not proved, is stated per term. Entries from the
OEIS were searched only by title and by term strings on 2026-12-24 (a weak check; repeat on the day of any submission).

Definition used throughout: for a finite set V of positive integers, ML(V) = max over real t of min over v in V of ||t v||,
where ||x|| is the distance from x to the nearest integer. V is primitive if gcd(V) = 1.

---------------------------------------------------------------------------------------------------------------------

## D1. Number of tight sets  (draft, NOT SUBMITTED)

    %N Number of primitive sets V of n positive integers with ML(V) = 1/(n+1) (tight sets for the lonely runner conjecture).
    %S 1,1,1,2,2,1,3,1,1,1,1,1,2
    %O 1,4
    %C ML(V) = max_{t real} min_{v in V} ||t*v||. The lonely runner conjecture states ML(V) >= 1/(n+1) for every set V of n
       positive integers; {1,...,n} attains equality, so a(n) >= 1.
    %C The sets for n <= 13: {1,...,n} for every n; n=4: {1,3,4,7}; n=5: {1,3,4,5,9}; n=7: {1,2,3,4,5,7,12} and
       {1,4,5,6,7,11,13}; n=13: {1,...,11,13,24}.
    %C For n == 1 (mod 6), n >= 7, the set obtained from {1,...,n} by replacing n-1 with 2(n-1) is tight (criterion of
       Goddyn and Wong; formalized in Lean 4 as theoremV_tight_iff, doi:10.5281/zenodo.24531012), so a(n) >= 2 for these n.
    %C Completeness of the list for each n is not claimed by this entry beyond the references: a census of all n-subsets of
       [1,63], 2 <= n <= 14 (doi:10.5281/zenodo.25553522), and classification statements in the literature [references to be
       confirmed at source before submission].
    %e a(4) = 2: ML({1,2,3,4}) = ML({1,3,4,7}) = 1/5.
    %Y Cf. D2 below.
    %K nonn,hard,more

Verification: the repository table data/T1_tight.tsv lists 18 sets (1+1+1+2+2+1+3+1+1+1+1+1+2); each has ML = 1/(n+1)
by both algorithms of the crate, with a certificate in certs/. That every tight set was found is NOT verified by the crate
beyond the windows of T2 (n = 2..8) and rests on the census and the literature named above.

---------------------------------------------------------------------------------------------------------------------

## D2 and D2'. The least value of ML above 1/(n+1): denominators and numerators  (draft, NOT SUBMITTED)

    %N Denominator of the least value of ML(V) above 1/(n+1) over sets V of n positive integers, in lowest terms.
    %S 5,7,9,11,33,23,17
    %O 2,1
    %C The values for n = 2..8 are 2/5, 2/7, 2/9, 2/11, 5/33, 3/23, 2/17 (numerators: D2').
    %C The value 2/(2n+1) is attained by {1,...,n-1,2n} (Kravitz). It is not the least value for n = 6 ({1,5,6,11,16,17},
       5/33) and n = 7 ({1,2,3,4,5,7,18}, 3/23); both values are certified in Lean 4 (doi:10.5281/zenodo.25553522).
    %C n = 2: pairs {a,b} coprime with a+b odd have ML = (a+b-1)/(2(a+b)).
    %C For n = 8 the term rests on an exhaustive computation over primitive 8-subsets of [1,24] together with literature
       claims [to be confirmed at source before submission].
    %K nonn,frac,hard,more

    %N Numerator of the least value of ML(V) above 1/(n+1) over sets V of n positive integers, in lowest terms.
    %S 2,2,2,2,5,3,2
    %O 2,1
    %K nonn,frac,hard,more
    (companion of the sequence above; to be submitted together with it)

Verification: data/T2_second_value.tsv. For n = 2..8 the crate enumerated every primitive n-subset of [1,H],
H = 300, 300, 150, 75, 52, 34, 24, and computed the exact ML of every set with ML <= 2/(2n+1); the least value above
1/(n+1) in each window is the value above (26 sets attain these values in the windows). The terms are therefore verified
only for sets with entries up to H. Whether the value is the least over ALL n-sets is a classification statement that the
crate does not prove; the entry must say so, or wait for a reference.

Held back (not drafted here): terms for n >= 9 and the number of sets attaining the value.
