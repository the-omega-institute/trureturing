using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class LargeSpacingSymbolDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/LargeSpacingSymbol";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026largespacing");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Hankel norm and the large-spacing phase average",
        H("The Hankel norm and the large-spacing phase average"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("original-operator-trace-norm-bounds"),
                DeclarationHandle.Create(Owner + ".originalOperator_traceNorm_bounds"),
                H("The Hankel trace norm has a strict lower bound and an explicit upper bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The negative eigenvalues give a strictly positive correction to the "
                    + "trace of one sixteenth. Summing the rank-one trace norm bounds through the half-integer "
                    + "rates gives the upper bound 1/(8√2)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-cell-symbol-uniform-hankel-error"),
                DeclarationHandle.Create(Owner + ".finiteCellSymbol_uniform_Hankel_error"),
                H("The cell-symbol trace norm approaches twice the Hankel trace norm uniformly in phase"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(
                    Ref("D5/S3/Quantum/Analysis/Hankel/FiniteCellKernel.forwardCellCrossing_ae"),
                    Text(" identifies each crossing with the shifted integral kernel. The distant crossings "
                    + "have a summable exponential bound. Splitting a cell at its midpoint puts the "
                    + "leading crossing and its adjoint in opposite blocks of a "
                    + "self-adjoint dilation. The error between the half-line operator and its compression "
                    + "then gives a bound by a constant times (1 + ℓ/2) exp(−ℓ/4) for ℓ ≥ 1, uniformly in phase."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normalized-cell-disturbance-large-spacing"),
                DeclarationHandle.Create(Owner + ".normalizedCellDisturbance_large_spacing"),
                H("The normalized phase mean gives the exact large-spacing coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(
                    Text("Integration over a full period preserves the uniform error. "),
                    Ref(Owner + ".continuousKernel_continuousAt_zero"),
                    Text(" verifies continuity of the kernel extension at zero. Its value there is the "
                    + "reciprocal of four times pi squared. Dividing the phase mean by that value gives "
                    + "8π² times the Hankel trace norm as the limit of the spacing times the normalized "
                    + "phase mean."))),
                DescribeRole.Theorem))));
}
