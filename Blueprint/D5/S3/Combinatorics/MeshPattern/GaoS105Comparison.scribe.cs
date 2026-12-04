using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.MeshPattern;

internal sealed class GaoS105ComparisonDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/MeshPattern/GaoS105Comparison.";
    private static readonly LibraryNoteRef IdentitySource =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/galehenbekgaokitaevlilizhanseitov2026mesh132");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The S105 record comparison.",
        H("The S105 record comparison"),
        Blocks(
            Describe.Lean(DescribeId.Create("gao-1-gaos105comparison"), DeclarationHandle.Create(Prefix + "occ_s105"),
                H("S105 and left-to-right minima"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(IdentitySource),
                Blocks(Paragraph(Text("Galehenbek et al., Theorem 3.1(iv), give the identity on nonempty permutations and credit Gao, Kitaev, Li and Zhanseitov's alternating-permutation preprint. In Lean the identity holds for every permutation of size n, including size zero. The increasing S105 mask counts n minus the number of left-to-right minima. Each right endpoint with an earlier smaller entry gives a unique occurrence by taking the rightmost such entry."))),
                DescribeRole.Theorem),
            Paragraph(Text("For all natural sizes n and counts k, the S105 recurrence coefficient is zero at size zero. At positive size it counts the separable permutations for which n minus the left-to-right-minimum count equals k. This substitutes the pointwise identity into the uniform coefficient theorem. If G(x,t) marks left-to-right minima on positive-size separable permutations, the record series in Chen–Kitaev–Zhang, Theorem 5, gives the S105 series G(xt,t⁻¹). The exponent of t for a size-n permutation with r minima is n − r."))),
        []));
}
