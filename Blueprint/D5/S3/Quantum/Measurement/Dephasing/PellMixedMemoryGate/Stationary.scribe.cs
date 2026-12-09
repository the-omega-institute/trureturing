using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing.PellMixedMemoryGate;

internal sealed class StationaryMixedMemoryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Stationary.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Stationary binary rational memory and its sharp entropy at a prescribed denominator.",
        H("Returning the binary mixed memory of a rational half-turn"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("joint-mixed-memory-reuse"),
                DeclarationHandle.Create(Module + "mixed_joint_reuse_iff"),
                H("The fixed joint gate returns exactly the stationary memories"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Write W for the symmetric Hadamard matrix with rows (1,1) and (1,-1). "
                    + "Let A = I + J for a rational skew matrix J with square -I on a nonempty finite data space. "
                    + "The gate W tensor A divided by two returns D in product with the calibrated data output on every rational data density exactly when W D W = 2 D."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stationary-binary-mixed-states"),
                DeclarationHandle.Create(Module + "stationary_mixed_state_iff"),
                H("The fixed rational binary density matrices"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Among symmetric rational trace-one binary matrices, stationarity and positive semidefiniteness hold exactly for D = (I + tW)/2 with 2t squared at most one. "
                    + "The stationary matrix equation fixes the relation between the first diagonal and the off-diagonal entry. The remaining quadratic form gives the bound on t."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binary-mixed-entropy"),
                DeclarationHandle.Create(Module + "mixed_state_linear_entropy"),
                H("The linear entropy is one half minus t squared"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact entropy follows from tracing the square of (I + tW)/2."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binary-mixed-denominator-bound"),
                DeclarationHandle.Create(Module + "mixed_state_denominator_bound"),
                H("The entropy is at least one over twice the denominator squared"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a positive semidefinite stationary state and an integer representation t = a/b with b nonzero, the integer b squared minus twice a squared is positive. The two-adic valuation excludes zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binary-mixed-pell-attainment"),
                DeclarationHandle.Create(Module + "mixed_state_pell_entropy"),
                H("Pell parameters attain the denominator bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When b squared minus twice a squared equals one, the state with t = a/b is a positive semidefinite trace-one matrix. Its entropy is exactly one over twice b squared."))),
                DescribeRole.Theorem),
            Paragraph(Text("[Book proof in English](https://books.trureturing.org/omega-unification/en/appendix-g-prototile-observer-readouts.html#mirror-arc-qomega-half-catalyst) · "
                + "[Book proof in Chinese](https://books.trureturing.org/omega-unification/zh/appendix-g-prototile-observer-readouts.html#mirror-arc-qomega-half-catalyst) · "
                + "[Formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1432#issuecomment-7407822096)")))));
}
