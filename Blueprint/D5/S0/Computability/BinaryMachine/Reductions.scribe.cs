using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.BinaryMachine;

internal sealed class ReductionsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Composition of polynomial many-one reductions.",
        H("Composition of polynomial many-one reductions"),
        Blocks(
            Paragraph(Text("Reduction transitivity composes total deterministic polynomial transducers and the two all-word membership equivalences. NP-hardness and completeness transfer consume that composition theorem; they supply no new SAT premise.")),
            Describe.Lean(
                DescribeId.Create("supplied-reductions"),
                DeclarationHandle.Create("D5/S0/Computability/BinaryMachine/Reductions.trans"),
                H("PolyRed.trans"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(
                    LibraryNoteRef.Create("D5/L/Computability/rbarish2026binarymachine")),
                Blocks(Paragraph(Text(
                    "The machine and complexity predicates come from the attributed source. "
                    + "The local proof translates both directions of the reduction predicate and "
                    + "applies the composition theorem from OmegaMath.Computability.ManyOne. "
                    + "See docs/reports/licenses/RBarishBinaryMachine.md for source and license details."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S0/Computability/BinaryMachine/Composition"))]));
}
