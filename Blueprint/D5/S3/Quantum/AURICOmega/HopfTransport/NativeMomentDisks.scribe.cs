using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class NativeMomentDisksDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/HopfTransport/NativeMomentDisks.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two sharp centered disk bounds characterize balanced phase couplings.",
        H("Balanced phase couplings"),
        Blocks(Describe.Lean(
            DescribeId.Create("balanced-law-disks"),
            DeclarationHandle.Create(Owner + "balanced_law_disks"),
            H("Sharp disk criteria for two block probability rules"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "The two moments specify the balanced weights of two phase blocks. " +
                "For equal block masses, both absolute moments are bounded by one half. " +
                "For an adaptive mass split, their absolute values have sum at most one. " +
                "The disk lies in each feasible region exactly when its stated squared-radius bound holds. " +
                "A tangent vector parallel to the longest normal certifies necessity."))),
            DescribeRole.Theorem))));
}
