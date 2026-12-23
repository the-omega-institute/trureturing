using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song1122SolutionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song1122Solution";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exponential generating function for 1122-avoiding Cayley words.",
        H("Exponential generating function for 1122-avoiding Cayley words"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("avoidanceegf-eq-paperegf"),
                DeclarationHandle.Create(Module + ".avoidanceEGF_eq_paperEGF"),
                H("The rational EGF at every degree"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("For every natural number n, the coefficient of x to the n on the left is the original 1122 avoider count divided by n factorial. On the right put J(x) equal to the integral from zero to one of x divided by 1 minus x minus x squared times u times (1 minus u). The result is one half times the sum of 1 and exp((1 minus x/2) J(x)) divided by 1 minus x. The reciprocal has unit constant coefficient. Integrate each polynomial coefficient of the reciprocated series, then apply the formal exponential at a series of constant coefficient zero. The proof solves the threshold equation by degree induction and recovers all counts by the beta identity. The analytic arctangent, radius of convergence, and other patterns lie outside the Lean theorem."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("song-2026-cayley-1122"),
                    ResolutionKind.Proved)))));
}
