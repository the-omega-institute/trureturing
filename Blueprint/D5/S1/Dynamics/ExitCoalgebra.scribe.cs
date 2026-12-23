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
                DescribeId.Create("exit-structure-bijective"),
                DeclarationHandle.Create(Gid + ".out_bijective"),
                H("The final carrier splits into exit labels and continuation states"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The M-type destructor is invertible. Transport that bijection from "
                    + "the polynomial presentation to the sum of the exit alphabet and "
                    + "the continuation carrier."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spine-inspect"),
                DeclarationHandle.Create(Gid + ".spine_inspect"),
                H("Every finite inspection of the spine continues without an exit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At each inspection step the spine returns to itself. Induction on "
                    + "the fuel shows that no finite fuel exposes an exit label."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("countdown-inspect"),
                DeclarationHandle.Create(Gid + ".countdown_inspect"),
                H("A countdown exits within a given inspection budget exactly at its threshold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The inspection returns the stored exit label precisely when the number "
                    + "of remaining steps is strictly less than the available fuel. Otherwise "
                    + "it exhausts the fuel without exposing a label."))),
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
