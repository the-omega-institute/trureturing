using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class TaggedBilateralDivisibilityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Radial tags give an exact guard for a normalized bilateral quaternion update.",
        H("Divisibility of a tagged bilateral update"),
        Blocks(
        Describe.Lean(
            DescribeId.Create("tagged-bilateral-guard-necessary"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/TaggedBilateralDivisibility.tagged_step_requires_guard"),
            H("Every enabled rule passes its radial guard"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("For guard-coprime norm factors, output tag and input readout, an integral tagged quotient implies "
                + "that the guard divides the input tag. The test applies to a competing rule without assuming that its original "
                + "denominator divides the untagged numerator on this input."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("tagged-bilateral-divisibility"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/TaggedBilateralDivisibility.tagged_step_iff"),
            H("The guard tests the input tag"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("The untagged input is paired with an integer quaternion readout witness. "
                    + "The bilateral numerator admits division by the original denominator on that input. "
                    + "The added guard is coprime to the product of the output tag, the two squared norms, and the absolute value of the readout. "
                    + "The tagged numerator admits division by the guard times the original denominator "
                    + "exactly when the guard divides the input tag.")),
                Paragraph(Text("Pair a possible integral quotient with the bilateral image of the readout witness. "
                    + "The two squared norms multiply the resulting scalar readout. Taking its absolute value "
                    + "and canceling the coprime factor proves necessity. For sufficiency, multiply the original "
                    + "integral quotient by the output tag and the quotient of the input tag by the guard.")),
                Paragraph(Text("In a prescribed finite Omega–FRACTRAN word, this criterion separates the radial "
                    + "instruction guard from the normalized quaternion action."))),
            DescribeRole.Theorem))));
}
