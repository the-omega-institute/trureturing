using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class MUBCheckerModularDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(
        ScribeNode.Create(
            "Packed modular exclusion of checkerboard residual pairs",
            H("Packed modular exclusion of checkerboard residual pairs"),
            Blocks(
                Describe.Lean(
                    DescribeId.Create("checkerboard-positive-residual-no-common-root"),
                    DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/MUBCheckerModular.actual_no_common13"),
                    H("The positive-majority residuals have no common characteristic-zero root"),
                    StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The exact integer residual lists admit a modular Bezout certificate at prime 13. A balanced-base identity verifies the certificate without a giant subdivision reduction; the separate consumers below connect the literal chart norms to the residual pair."))), DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("checkerboard-negative-residual-no-common-root"),
                    DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/MUBCheckerModular.actual_no_common23"),
                    H("The negative-majority residuals have no common characteristic-zero root"),
                    StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The degree-112 integer residual pair is excluded by the same degree-preserving determinant transport at prime 23. This does not supply the physical chart."))), DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("checkerboard-positive-chart-no-pair"),
                    DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/MUBCheckerModular.positive_chart_no_pair"),
                    H("The two positive-majority chart half norms cannot vanish together"),
                    StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("Exact packed reflection and positivity connect the supplied chart to its modular residual pair."))), DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("checkerboard-negative-chart-no-pair"),
                    DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/MUBCheckerModular.negative_chart_no_pair"),
                    H("The two negative-majority chart half norms cannot vanish together"),
                    StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The same native factorization, positive factors, and modular transfer exclude this pair. The geometric supplier of the chart is separate."))), DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("checkerboard-supplied-cyclic-phase-impossible"),
                    DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/MUBCheckerModular.reciprocal_checkerboard_impossible"),
                    H("The supplied checkerboard scalar chart is inconsistent"),
                    StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("Native transport from the given scalar phase and reciprocal equations through both majority cases gives a contradiction. No assertion supplies this chart for an arbitrary candidate."))), DescribeRole.Theorem))));
}
