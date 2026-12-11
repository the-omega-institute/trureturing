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
                Blocks(Paragraph(Text("A common change of the two local coordinates leaves the difference unchanged and changes only the sum by a multiple of the single generator. The converse uses an explicit half. The class-field identification of the coordinates is a separate arithmetic argument."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("norm-genus-cayley"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/RationalNormGenus.full_coefficient_divisible"),
                H("A literal invariant character blocks a Cayley coefficient"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A rotation-invariant character annihilates the original Cayley image by cancellation of its surjective denominator. When the actual even generator has normalized value one, its quadratic multiplication coefficient is divisible by the full character order."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("norm-genus-rank-two"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/RationalNormGenus.rank_two_coinvariant_kernel"),
                H("The scalar coinvariant reduction has its exact principal kernel"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Reduction to the greatest-common-divisor modulus is onto, with kernel exactly the principal multiples of the actual Cayley coefficient. The proof uses integral Bezout and works without a chosen nonzero coefficient."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("norm-genus-cubic-zero"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/RationalNormGenus.cubic_coinvariant_zero"),
                H("Vanishing coinvariants force the cubic primary group to vanish"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The third difference of a cubic rotation is exactly three times another integral endomorphism. Iterating it through the actual exponent bound shows that a surjective difference can act only on the zero group."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("norm-genus-tame-anchor"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/RationalNormGenus.same_anchor_reduction"),
                H("The two tame cubics have the same literal anchor factors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At the same rational prime three, both cubic residue polynomials factor as the same degree-one factor times the same irreducible quadratic. The written number-field comparison uses their different uniformizer norm classes; this polynomial endpoint does not assert that ideal-class calculation by itself."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("norm-genus-tame-units"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/RationalNormGenus.tame_local_norm_values"),
                H("Exact tame local norm readouts distinguish the fields"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal prime-three residue is a noncube in both residue fields. At the second tame prime, the residue of thirty-one has the same nontrivial cubic character, providing the uniformizer comparison once the exact field norm is used. No hypothetical Wall–Sun–Sun prime is evaluated."))), DescribeRole.Theorem))));
}
