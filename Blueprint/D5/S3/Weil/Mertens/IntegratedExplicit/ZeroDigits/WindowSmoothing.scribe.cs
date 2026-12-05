using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits;

internal sealed class WindowSmoothingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/WindowSmoothing";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Transfer from the centered formula to positive windows", H("Transfer from the centered formula to positive windows"),
        Blocks(
            Describe.Lean(DescribeId.Create("signed-smoothing-sharp-positive-window"),
                DeclarationHandle.Create(Module + ".signed_smoothing_sharp_positive_window"),
                H("Signed smoothing sharp positive window"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Integrating the convolution over the window averages the mass of the translated half-open windows. Use the closed endpoint estimates and the unit mass of the kernel."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sharp-positive-window-of-integrated-explicit-formula"),
                DeclarationHandle.Create(Module + ".sharp_positive_window_of_integrated_explicit_formula"),
                H("Sharp positive window of integrated explicit formula"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The centered cosine identity supplies the exact convolution density. The error relative to the sharp positive window is bounded by a kernel-dependent constant times log(2 + T)."))),
                DescribeRole.Theorem))));
}
