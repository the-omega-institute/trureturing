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
                    Blocks(Paragraph(Text("The exact integer residual lists admit a modular Bezout certificate at prime 13. A balanced-base identity verifies the certificate without a giant subdivision reduction; the separate phase-to-factored-residual identity remains written."))), DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("checkerboard-negative-residual-no-common-root"),
                    DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/MUBCheckerModular.actual_no_common23"),
                    H("The negative-majority residuals have no common characteristic-zero root"),
                    StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("The degree-112 integer residual pair is excluded by the same degree-preserving determinant transport at prime 23. This does not supply the physical chart."))), DescribeRole.Theorem))));
}
