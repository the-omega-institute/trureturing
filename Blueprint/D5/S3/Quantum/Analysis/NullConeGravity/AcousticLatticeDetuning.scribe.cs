using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class AcousticLatticeDetuningDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The squared integer area controls positive acoustic detuning under a sharp three-mode cutoff.",
        H("Positive acoustic detuning on the integer lattice"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("acoustic-lattice-detuning"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/AcousticLatticeDetuning.acoustic_lattice_detuning"),
                H("A lower gap inequality and near-collinear witnesses"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The normalized mismatch is the sum of the two input lengths minus the length of their sum. For nonzero integer inputs, a positive mismatch satisfies the polynomial lower inequality when all three lengths are bounded by a common radius of at least one.")),
                    Paragraph(Text("The product of two differences of squared lengths equals four times the squared integer area. A nonzero area is at least one. In the zero-area case, a positive mismatch forces the output length to equal the absolute difference of the input lengths. The gap is then twice the smaller input length, which is at least two.")),
                    Paragraph(Text("For the neighboring modes with coordinates (n, 1, 0) and (n + 1, 1, 0), the squared area equals one and the two lengths differ by at most one. The output length bounds both inputs. The same identity gives an upper bound that matches the leading inverse-cubic scale. These are arithmetic bounds for the dispersion mismatch. The cubic matrix entries and their operator domains require their separate pressure-model calculation."))),
                DescribeRole.Theorem)
        ), []));
}
