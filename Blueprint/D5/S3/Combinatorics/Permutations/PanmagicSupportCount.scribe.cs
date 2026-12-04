using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutations;

internal sealed class PanmagicSupportCountDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/koshkinlee2025panmagic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Count the frequency pairs produced by affine panmagic slopes in residue rings.",
        H("Counting the affine panmagic frequency support"),
        Blocks(Describe.Lean(
            DescribeId.Create("panmagic-support-card-factorization"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/Permutations/PanmagicSupportCount.support_card_factorization"),
            H("The number of frequency pairs factors over prime powers"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(
                "For every positive order n divisible by neither 2 nor 3, the number of supported pairs is the product over the prime powers exactly dividing n of one plus (p minus one) times (p minus three) times the sum of p to the power 2j over 0 ≤ j < e, where e is the exponent of p. Use coordinates (r,s) in which r equals minus the allowed slope times s. An allowed slope and both its neighbors are units. In modulus p to the power e, the pairs with s a unit are in bijection with the choices of that unit and of the slope. Pairs with s a nonunit arise by multiplication by p from the support at the previous power. The count starts with one pair at modulus one. For coprime moduli each local frequency pair and its local slope witness combine by the Chinese remainder theorem."))),
            DescribeRole.Theorem)),
        []));
}
