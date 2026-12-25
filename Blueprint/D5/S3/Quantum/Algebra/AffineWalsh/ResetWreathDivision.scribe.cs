using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class ResetWreathDivisionDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/Algebra/AffineWalsh/ResetWreathDivision";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The conjugation lift embeds in the regular reset wreath and maps onto the affine endomorphisms.",
        H("Dividing the regular reset wreath action"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("regular-reset-wreath-idempotent-iff"),
                DeclarationHandle.Create(Gid + ".regularResetWreath_idempotent_iff"),
                H("Idempotence in the regular reset wreath"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The group multiplier is the second output at the input consisting of zero "
                    + "and the group identity. Idempotence forces this multiplier to be the identity "
                    + "by group cancellation. With the group coordinate fixed, iteration uses the "
                    + "same reset twice, which agrees with applying it once."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("lift-monoid-divides-regular-reset-wreath"),
                DeclarationHandle.Create(Gid + ".liftMonoid_divides_regularResetWreath"),
                H("The concrete conjugation lift gives the scalar-affine quotient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The reset monoid consists of the identity and the constant maps. Every reset "
                        + "is idempotent. In the product of two lifted pairs, the first unit conjugates "
                        + "the second reset before the resets compose. The unit coordinates multiply.")),
                    Paragraph(Text(
                        "An affine map with a nonzero multiplier lifts through the affine-unit register. "
                        + "A constant map lifts as a reset. The surjective homomorphism sends each lifted "
                        + "pair to the composite of its reset after its affine unit.")),
                    Paragraph(Text(
                        "Change the field coordinate by the inverse of the current group coordinate. "
                        + "The lifted reset at each destination group coordinate then lies in the reset "
                        + "monoid, giving an injective homomorphism into the regular wreath action."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("scalar-affine-divides-regular-reset-wreath"),
                DeclarationHandle.Create(Gid + ".scalarAffine_divides_regularResetWreath"),
                H("The scalar affine monoid divides the regular reset wreath"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The concrete conjugation lift supplies the submonoid together with both maps."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("resets-card"),
                DeclarationHandle.Create(Gid + ".resets_card"),
                H("The reset maps are the constants and the identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each field element gives a distinct constant map. The identity differs "
                    + "from every constant because its values at zero and one are distinct."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("lift-monoid-card"),
                DeclarationHandle.Create(Gid + ".liftMonoid_card"),
                H("The conjugation lift has one element per reset and unit pair"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The second output of a lifted map at the identity register determines the "
                    + "scalar affine unit. After this unit is fixed, its inverse recovers which "
                    + "reset was applied to the field coordinate."))),
                DescribeRole.Theorem))));
}
