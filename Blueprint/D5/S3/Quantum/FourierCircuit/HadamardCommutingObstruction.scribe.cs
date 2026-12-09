using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class HadamardCommutingObstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Paired Born data and Bell positivity exclude a commuting Hadamard branch",
        H("Paired Born data and Bell positivity exclude a commuting Hadamard branch"), Blocks(
            Describe.Lean(DescribeId.Create("mub-paired-coordinate-cap"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/HadamardCommutingObstruction.paired_coordinate_cap"),
                H("Paired Fourier triangle tests bound each individual site dot"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the three site dots sum to zero, the two signed Heron inequalities force every individual dot to have magnitude less than three quarters. Unlike a summed energy estimate, this bound transfers separately to every spectral coordinate exposed by a Hadamard site pair."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-hadamard-actual-mode-gram"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/HadamardCommutingObstruction.actual_mode_gram"),
                H("Literal Bloch factors have orthogonal Hadamard mode columns"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Transform the actual real Bloch columns by the same Hadamard that diagonalizes their site Gram. Their Gram is exactly diagonal. Thus the three displayed cross-mode expansions are built from the original columns, not a separate singular-vector choice or a diagonal surrogate."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-hadamard-cross-one-two"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/HadamardCommutingObstruction.actual_cross_12"),
                H("The two common site modes give the original cross Pauli matrix"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For sectors one and two, their distinct zero columns leave just shared modes zero and three. The other two pair formulas follow cyclically. The squares of the singular amplitudes are products of the paired diagonal eigenvalues; supplying the physical Bell cap still uses the two-mode positivity adapter."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-commuting-hadamard-exclusion"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/HadamardCommutingObstruction.commuting_Hadamard_exclusion"),
                H("The three literal Hadamard site readouts cannot pass all three Bell caps"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take three commuting rank-three marginal Grams with this real Hadamard site frame, distinct kernel axes and the displayed trace-normalized spectra. Paired Heron applied only to pairs incident to site zero forces the nonzero eigenvalues above one half. Some pair of the three fourth-mode eigenvalues has product at least one; the other shared mode already has amplitude strictly above one. This contradicts its two-mode Bell cap. No cyclic equality of spectra, arrowhead shear, unrestricted simultaneous diagonalization or MUB-six solution is asserted."))), DescribeRole.Theorem))));
}
