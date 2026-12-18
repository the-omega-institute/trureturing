using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class RationalNormGenusDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rational norm genus characters and Cayley coefficients",
        H("Rational norm genus characters and Cayley coefficients"), Blocks(
            Describe.Lean(DescribeId.Create("norm-genus-diagonal"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/RationalNormGenus.diagonal_relation_iff"),
                H("The common relation is entirely in the plus coordinate"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In a commutative ring with an element r satisfying r+r=1, two coordinate pairs differ by a common multiple of the generator exactly when their differences agree and their sums differ by a multiple of that generator. The converse uses r to halve that multiple."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("norm-genus-rank-two"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/RationalNormGenus.rank_two_coinvariant_kernel"),
                H("The scalar coinvariant reduction has its exact principal kernel"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Reduction from ZMod m to ZMod gcd(a,m) is onto, with kernel the multiples of a. The proof uses integral Bezout and allows a or m to be zero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("norm-genus-cubic-zero"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/RationalNormGenus.cubic_coinvariant_zero"),
                H("Vanishing coinvariants force the cubic primary group to vanish"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The third difference of a cubic rotation is exactly three times another integral endomorphism. If the rotation cubed is the identity, its difference from the identity is surjective, and one power of three annihilates the entire group, iterating this identity proves that the group is zero."))), DescribeRole.Theorem))));
}
