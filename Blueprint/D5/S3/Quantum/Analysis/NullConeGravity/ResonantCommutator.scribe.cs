using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class ResonantCommutatorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Common approximate energies force a bounded off-diagonal commutator form to vanish in the limit.",
        H("The commutator at a shared spectral value"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("resonant-commutator-entry"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/ResonantCommutator.tendsto_commutator_entry"),
                H("The commutator form tends to zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a bounded complex linear map A between two complex inner-product spaces, with a norm-bounded sequence in each space. Give each vector an image vector, and suppose the two image residuals at the same real energy tend to zero in norm.")),
                    Paragraph(Text("The difference of the two cross-channel matrix entries tends to zero. Subtract the common real scalar from both image vectors. Its two contributions cancel by conjugate linearity on the left and linearity on the right. Cauchy–Schwarz and the operator norm bound the remaining difference by the norm of A times a weighted sum of the two vanishing residuals. The weights bound the norm of the test vector in the other space.")),
                    Paragraph(Text("In a shape-energy representation the vectors can be localized in shrinking energy windows. The theorem can be used to test the first variation of a projector from the values of the unperturbed generators on those vectors."))),
                DescribeRole.Theorem)
        ), []));
}
