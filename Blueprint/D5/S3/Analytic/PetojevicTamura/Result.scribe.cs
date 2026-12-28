using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.PetojevicTamura;

internal sealed class ResultDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/PetojevicTamura/Result.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/petojevictamura2026collatzprimes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Prime density for bounded finite-defect Collatz invariance.",
        H("Prime density for bounded finite-defect Collatz invariance"), Blocks(
            Describe.Lean(DescribeId.Create("petojevic-tamura-uniform-prime-comparison"),
                DeclarationHandle.Create(Prefix + "problem144Original"), H("One cutoff for every eligible set"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The shortcut map T sends even n to n/2 and odd n to (3n+1)/2. Fix a natural cutoff K and a positive real tolerance ε. There exists a real X at least 2 such that, for every real x at least X and every set G of positive integers, if the symmetric difference of G and the inverse image of G under T is finite and its maximum is at most K, then discrepancy G x is strictly less than ε. The empty defect has maximum zero.")),
                    Paragraph(Text("Theorem 12.53 of Aleksandar Petojević and Shunya Tamura gives the comparison from classical RH. The frozen riemannHypothesis theorem in D5.S3.Zeros.GRH supplies that premise, so their published theorem already entails the limit in Problem 14.4. The Lean reconstruction uses the frozen theorem to locate each open-strip zero of the zeta function on the critical line in the Selberg estimate. The reconstruction uses a uniform logarithmic-depth coalescence estimate for the entire signed-shift window, transferred to exceptional dyadic residue classes."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("petojevic-tamura-supremum-limit"),
                DeclarationHandle.Create(Prefix + "problem144OriginalSupremum"), H("The limit in Problem 14.4"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every natural K, the supremum of discrepancy G x over all sets G of positive integers with finite symmetric difference from their inverse image under T and with defect maximum at most K tends to zero as the real variable x tends to positive infinity. The empty defect has maximum zero. For real x and a set G of positive integers, discrepancy G x is the absolute difference between the number of primes in G at most the natural floor of x divided by the total number of primes at most that floor, and the number of positive members of G at most that floor divided by the real x.")),
                    Paragraph(Text("The empty set is eligible. The uniform estimate bounds every eligible discrepancy by half of any given positive tolerance for all sufficiently large x."))),
                DescribeRole.Theorem))));
}
