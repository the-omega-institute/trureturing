using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class TypedSKSixStateAcceptanceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One fixed six-state program checks a typed SK request and verifies its submitted normal form.",
        H("Proof acceptance on the six-state tape"),
        Blocks(
            Theorem("request_exact", "Load a single canonical request",
                "The request carries the context, term and declared type together with two source "
                + "budgets and the submitted normal form. The decoder recovers exactly the original "
                + "request. It checks that the normal-form frame carries the original context. "
                + "A malformed numerical frame has no decoded request."),
            Theorem("check_short_circuit", "Stop before evaluation when the check fails",
                "The fixed program first checks the original input with the checking budget. "
                + "An error, a rejection or a type mismatch determines the entire result. "
                + "At that point any replacement evaluator yields the same verdict, even if "
                + "the replacement has no value. Only a matching affirmative check starts "
                + "the evaluator on the same input with its independent budget."),
            Theorem("run_correct_at", "Read a computed verdict on either controller",
                "For a numerical program and input that compute a verdict code, the table "
                + "and circuit agree at every common budget. If either controller halts, "
                + "its decision bit is true and its complete tape decodes to that verdict."),
            Theorem("run_witness_at", "Find a shared terminal tape for a computed verdict",
                "If the numerical program computes a verdict code, a finite common budget "
                + "takes both physical controllers to the same true halt and complete tape. "
                + "Decoding that tape recovers the verdict."),
            Theorem("run_correct", "Read the original acceptance verdict",
                "At every common outer budget the six-state table and its circuit agree. "
                + "A terminal tape yields the full original acceptance result. Its code "
                + "distinguishes success, the four errors at either source stage, the two "
                + "rejections, the declared type mismatch and the complete normal-form mismatch."),
            Theorem("run_witness", "Use a common finite budget and terminal tape",
                "For each canonical request some finite outer budget gives the same terminal "
                + "tape for both controllers. That tape yields the original verdict even when "
                + "a submitted source budget was too small. The existence of this outer budget "
                + "gives no practical bound on loading the encoded request."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
