using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FairDivision.Necklace;

internal sealed class FairCompletionsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/FairDivision/Necklace/FairCompletions";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Words/alonetal2026fairnecklaces");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Colour quotas characterize feasibility, and same-colour exchanges connect every fibre of fair completions.",
        H("Fair completions and same-colour exchanges"),
        Blocks(
            Paragraph(Text("When each colour has even cardinality, a partial assignment can be completed fairly exactly when neither sign is prescribed more than half of any colour.")),
            Paragraph(Text("If two fair completions disagree on a bead, fairness supplies an opposite disagreement of the same colour. Both disagreements are at unassigned positions. Swapping them reduces the symmetric difference and stays within the completion graph.")),
            Describe.Lean(
                DescribeId.Create("fair-completions-assignment"),
                DeclarationHandle.Create(Module + ".Assignment"),
                H("Assignment"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The finite set of positions assigned the positive sign."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("fair-completions-partial"),
                DeclarationHandle.Create(Module + ".Partial"),
                H("Partial"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An optional Boolean sign for each bead position."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("fair-completions-fibre"),
                DeclarationHandle.Create(Module + ".fibre"),
                H("Fibre"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The set of all positions of a given colour."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("fair-completions-plus-in"),
                DeclarationHandle.Create(Module + ".plusIn"),
                H("Plus in"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The positive positions of a given colour."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("fair-completions-fixed"),
                DeclarationHandle.Create(Module + ".fixed"),
                H("Fixed"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The positions of the specified colour prescribed the specified sign."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("fair-completions-fair"),
                DeclarationHandle.Create(Module + ".Fair"),
                H("Fair"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Within each colour, the positive and negative position counts agree."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("fair-completions-extends"),
                DeclarationHandle.Create(Module + ".Extends"),
                H("Extends"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The full assignment respects all the prescribed positive and negative positions."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("fair-completions-no-overfill"),
                DeclarationHandle.Create(Module + ".NoOverfill"),
                H("No overfill"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every colour and sign, the prescribed count is at most half the fibre size using natural division."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("fair-completions-completion"),
                DeclarationHandle.Create(Module + ".Completion"),
                H("Completion"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A full assignment that is fair and extends the given partial assignment."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("fair-completions-mem-fibre"),
                DeclarationHandle.Create(Module + ".mem_fibre"),
                H("Mem fibre"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A position belongs to the fibre exactly when it has the chosen colour."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fair-completions-fair-iff-card-plus-eq-half"),
                DeclarationHandle.Create(Module + ".fair_iff_card_plus_eq_half"),
                H("Fair iff card plus eq half"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Under even colour counts, fairness is equivalent to assigning half of each fibre to the positive side."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fair-completions-nonempty-completion-iff"),
                DeclarationHandle.Create(Module + ".nonempty_completion_iff"),
                H("Nonempty completion iff"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Under even colour counts, the completion subtype is inhabited exactly when the partial assignment satisfies both sign quotas for each colour."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fair-completions-exchange"),
                DeclarationHandle.Create(Module + ".Exchange"),
                H("Exchange"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Swap a positive and a negative unassigned position of the same colour."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("fair-completions-graph"),
                DeclarationHandle.Create(Module + ".graph"),
                H("Graph"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The simple graph of fair completions under exchanges at unassigned positions."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("fair-completions-reachable"),
                DeclarationHandle.Create(Module + ".reachable"),
                H("Reachable"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Any two fair completions are joined in the exchange graph."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fair-completions-sign"),
                DeclarationHandle.Create(Module + ".sign"),
                H("Sign"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Read the Boolean sign from membership in the positive set."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("fair-completions-completes-iff-extends"),
                DeclarationHandle.Create(Module + ".completes_iff_extends"),
                H("Completes iff extends"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Ordered sign lists complete exactly when the corresponding full assignment respects every prescribed sign."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fair-completions-completes-iff-exists-assignment"),
                DeclarationHandle.Create(Module + ".completes_iff_exists_assignment"),
                H("Completes iff exists assignment"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every completing Boolean list is the ordered sign word of an extending full assignment, and conversely."))),
                DescribeRole.Theorem))));
}
