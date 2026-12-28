using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Dynamics;

internal sealed class SerialBooleanCorrectionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ObserverMemory/Dynamics/SerialBooleanCorrection.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In a pair of serial Boolean tables, access to the two old entries visited by a query allows an error-driven rule to learn with a sharp bound on row edits.",
        H("Local correction of serial Boolean tables"),
        Blocks(
            Describe.Lean(DescribeId.Create("fixed-subset-fails"),
                DeclarationHandle.Create(Owner + "fixed_subset_fails"), H("A fixed subset leaves an error"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Start with constant hidden and output tables and a nonconstant target. Leave correct queries unchanged and flip a fixed subset of the two old visited rows at every error. After every finite query schedule, at least one input remains incorrect.")),
                    Paragraph(Text("If a table is never changed, its initial constancy keeps the composed prediction constant. If both rows flip on a wrong query, either the old output table was constant and the queried input stays wrong, or the two output entries become equal and the prediction becomes constant."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("serial-edit-bound"),
                DeclarationHandle.Create(Owner + "edit_bound"), H("An exact potential balance bounds edits"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Use an arbitrary finite hidden carrier and a Boolean output table. On error the complement of the old observed output is the target bit. When the old hidden bit differs from that bit, change the hidden row. Otherwise change the output row addressed by the old hidden bit. Correct queries leave both tables unchanged.")),
                    Paragraph(Text("Each edit decreases the sum of the hidden-table Hamming distance to the target and the output-table Hamming distance to identity by one. When all rows differ from those reference tables, both layers are complemented and their composition already agrees with the target. Thus every finite schedule on R hidden rows has at most R + 1 edits."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("serial-learning-iff"),
                DeclarationHandle.Create(Owner + "learns_iff"), H("Persistent error recurrence is sufficient and necessary"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The run is eventually constant at a state that predicts the target on every input exactly when each input that is wrong throughout any suffix is queried somewhere in that suffix.")),
                    Paragraph(Text("The finite potential reaches a minimum along the actual schedule, after which no edit occurs. Any wrong input at that state would be persistently wrong. A further query at that input would lower the potential. A fully correct stable state itself rules out a persistently wrong input."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("serial-edit-attained"),
                DeclarationHandle.Create(Owner + "edit_bound_attained"), H("The rule can require every edit in the bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For each finite nonempty hidden carrier, some target, initial state and schedule first attain a correct composition after R + 1 queries and R + 1 edits under this rule.")),
                    Paragraph(Text("Use the constant true target and both tables initially false. Visit every hidden row once while the old output stays false. One repeat corrects the visited output row. When R = 1 the same two edits suffice and the first one still leaves an error."))),
                DescribeRole.Theorem)),
        []));
}
