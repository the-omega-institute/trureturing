using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SetFamily;

internal sealed class IrredundantExchangeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/SetFamily/IrredundantExchange";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Exact irredundant exchange for a finite cover of paired positions.",
            "evidence-not-specified-by-formal-manifest"),
        H("Irredundant Exchange for Paired Covers"),
        Blocks(
            Node("Owners", "owner-assignment", "Owner assignment",
                "An owner assignment maps each label and Boolean position to a factor. "
                + "The two positions of a label may have the same owner."),
            Node("Inside", "inside", "Internal positions",
                "A label is inside a finite set of factors when both its positions have owners in that set."),
            Node("internal", "internal-labels", "Internal labels",
                "Filter the finite set of all labels to those with both owners inside the given factor set."),
            Node("mem_internal", "mem-internal", "Membership in the internal label set",
                "A label belongs to the filtered set exactly when both owners lie in the factor set. "
                + "This characterization is used in the exchange proof and its semigroup application.",
                DescribeRole.Lemma),
            Node("Omits", "omission-relation", "Omission relation",
                "For each label, Boolean position and factor, the relation records whether the factor omits that position."),
            Node("CanReplace", "local-replacement", "Local replacement hypothesis",
                "For any label and any two factors omitting its false and true positions respectively, "
                + "there is a realized omission predicate covering both positions of the label. "
                + "Every position it omits must be omitted by at least one of those two factors."),
            Node("ExchangeCovers", "exchange-covers", "Coverage after replacement",
                "For every label and position, at least one retained factor or a replacement indexed by an internal label omits it."),
            Node("irredundant_exchange", "irredundant-exchange", "An exchange removes exactly one factor",
                "Let the label and factor types be finite, with fewer labels than factors. Every position "
                + "must be omitted by a factor, each factor must alone omit some position, and the local "
                + "replacement hypothesis must hold for the chosen realization predicate. Then there are "
                + "an owner assignment, a finite set of removed factors and a family of realized replacements "
                + "indexed by all labels. Keep the factors outside the removed set and use just the "
                + "replacements for internal labels. The two counts sum to one less than the original "
                + "factor count. Together they cover all positions, and each retained factor and each used "
                + "replacement alone omits some position.",
                DescribeRole.Theorem,
                "The first minimization ranges over valid owner assignments and nonempty factor sets "
                + "with fewer incident labels than factors. The resulting closed set has the cut properties "
                + "of a tree. A second minimization chooses a branch whose exchange still covers every "
                + "position. Shrinking that branch would lose coverage, which supplies private witnesses "
                + "for the replacements. The old private witnesses certify the surviving factors."),
            Paragraph(Text("The argument is used for García-Sánchez and O’Neill’s Conjecture 3.9. "
                + "[Public proof](https://github.com/the-omega-institute/trureturing/issues/36840#issuecomment-7300820972)")))));

    private static DocumentBlock Node(string name, string id, string title, string statement,
        DescribeRole role = DescribeRole.Definition, string? proof = null) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(title),
        StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
        proof is null ? Blocks(Paragraph(Text(statement))) :
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), role);
}
