using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.SubsetProducts;

internal sealed class DihedralOddPairCountsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/FiniteGroups/SubsetProducts/DihedralOddPairCounts.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGroups/mandalneetu2026dicyclic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact size-two comparison counts in dihedral groups of twice odd order.",
        H("Two-element comparison classes in odd dihedral groups"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dihedral-odd-pair-counts"),
                DeclarationHandle.Create(Prefix + "dihedral_odd_pair_counts"),
                H("Exact odd dihedral pair counts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Let q ≥ 1 be odd. For the unordered two-element subsets A of "
                        + "Mathlib's DihedralGroup q, compare |AA| with |AA⁻¹|, where each "
                        + "right quotient has the form ab⁻¹. The numbers of strict product, "
                        + "strict quotient and balanced subsets are q(q − 1), 0 and q², "
                        + "respectively. This is the statement of request 913, note Lemma 5. "
                        + "Mandal and Neetu's Question 6.3 supplies the parity motivation.")),
                    Paragraph(Text(
                        "Distinct rotations give cardinalities (3, 3), as do distinct "
                        + "reflections. For a rotation of exponent i paired with a reflection, "
                        + "the cardinalities are (2, 2) if i = 0 and (4, 2) otherwise. "
                        + "These distinctions use injectivity of doubling on ZMod q. The strict "
                        + "product class is in bijection with the nonzero rotation exponents "
                        + "paired with arbitrary reflection exponents. The strict quotient class "
                        + "is empty, so subtracting q(q − 1) from the total of (2q choose 2) "
                        + "gives q² balanced pairs. At q = 1 the sole pair is balanced.")),
                    Paragraph(Text(
                        "The dicyclic comparison count congruence applies to QuaternionGroup "
                        + "(2ʳq) at subset size 2^(r+2). Its scale factor is 2^(r+1), so the "
                        + "quotient counts are taken at size two. The resulting strict product "
                        + "and strict quotient counts are even, and the balanced count is odd."))),
                DescribeRole.Theorem))));
}
