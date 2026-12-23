using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics;

internal sealed class ExitCoalgebraDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S1/Dynamics/ExitCoalgebra";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The final exit-or-continue coalgebra has an infinite continuing state. The bijective countdown fails finality.",
        H("Finality for the exit-or-continue coalgebra"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("exit-final-universal"),
                DeclarationHandle.Create(Gid + ".final_universal"),
                H("Every exit-or-continue coalgebra has one map to the final carrier"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each exit label has no successor and continuation has one successor. "
                    + "This describes a polynomial functor naturally equivalent to a sum of "
                    + "the exit alphabet and the input type. The polynomial M-type supplies "
                    + "the unique corecursive map after transport through that equivalence."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("unique-continuing-spine"),
                DeclarationHandle.Create(Gid + ".unique_spine"),
                H("The final carrier has a unique self-continuing state"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Apply finality to the one-state coalgebra whose transition always continues. "
                    + "A coalgebra map from this source is exactly a choice of a state that "
                    + "continues to itself."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("countdown-missing-singleton-morphism"),
                DeclarationHandle.Create(Gid + ".countdown_missing_singleton_morphism"),
                H("The bijective countdown lacks the map from the singleton loop"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The countdown exits at zero and reduces a positive counter by one. "
                    + "The structure map is bijective. A map from the singleton loop would "
                    + "give a counter equal to its successor, which is impossible."))),
                DescribeRole.Theorem))));
}
