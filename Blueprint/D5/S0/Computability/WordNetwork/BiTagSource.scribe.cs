using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagSourceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/BiTagSource.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A bi-tag step uses its production table, and the initial right tape determines its dataword.",
        H("Bi-tag source steps and the two-sided initial tape"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("bi-tag-source-produce"),
                DeclarationHandle.Create(Prefix + "produce"),
                H("Build the nonterminal successor"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Keep the unconsumed letters, append the production's one or two letters "
                    + "and its new tag, and carry forward the production table and spacer count."))),
                DescribeRole.Definition),
            Theorem("source_step_spec", "Source steps",
                "A leading letter moves to the end. A leading terminal tag returns the "
                + "present dataword. A leading nonterminal tag and the letter after it "
                + "are consumed, and the table's one- or two-letter production and new "
                + "tag are appended in order. Every continuing configuration retains "
                + "the table, the spacer count, and at least one letter."),
            Theorem("initial_spec", "Domain of the two-sided loader",
                "The restricted entry accepts exactly when there is a nonterminal "
                + "production index. The input already contains a letter, so this "
                + "means there are at least two tags. The head starts on the first "
                + "encoded data symbol. The left list stores the production code and "
                + "spacers, and the right list stores the encoded dataword. Zero "
                + "spacers and an already terminal source word are permitted."),
            Theorem("decode_loaded", "Decoding the initial right tape",
                "The decoder reads only the right list and the two alphabet sizes. "
                + "It removes the final b and reads each separator as the end of "
                + "a run. A nonterminal tag can be combined with the following letter "
                + "or occupy a final run of its own. The decoder recovers the tag and "
                + "the two ordered letter lists, including for a one-tag alphabet. "
                + "A post-execution tape needs a separate result observation."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create("bi-tag-source-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
