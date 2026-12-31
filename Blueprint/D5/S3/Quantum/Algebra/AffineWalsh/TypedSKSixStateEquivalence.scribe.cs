using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class TypedSKSixStateEquivalenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateEquivalence.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual six-state acceptance with an observed terminal tape characterizes annotated SK typing and derivability.",
        H("Six-state acceptance of annotated SK proofs"),
        Blocks(
            Theorem("first_budget_at", "The first halt from an agreeing configuration",
                "Fix the original six-state table and a configuration. Assume the table and circuit agree "
                + "at every budget, and that a true halt of the table has a complete tape that reads back "
                + "the specified verdict. This halt witnesses a budget with a result. Every smaller budget "
                + "than the least budget with a result is exhausted. At the least budget both runners halt "
                + "with a true decision bit, the same complete tape, and that verdict."),
            Theorem("first_budget_spec", "The first actual outcome",
                "A search through the budgets of the actual table has a result because the fixed "
                + "acceptance program has a true halting witness. Every earlier budget is exhausted. "
                + "The first sufficient budget makes both implementations halt with the same complete "
                + "tape and the original acceptance result."),
            Theorem("accepts_request_iff", "Bind the outcome to its submission",
                "A given request is accepted exactly when its original proof replay accepts. "
                + "This six-state observation includes the actual halt and the terminal-tape readout."),
            Theorem("accepts_iff_type", "A fixed term and a varying submission",
                "Holding context, annotated term and type fixed, a successful evidence frame, outer "
                + "budget and terminal tape exist precisely when the term has that type."),
            Theorem("derives_iff_six_state", "Quantify the submitted term",
                "Hilbert derivability is equivalent to the existence of an annotated term, proof "
                + "evidence, outer budget and actual successfully observed halt. These quantifiers "
                + "are over the original request and the full terminal tape."))));

    private static DocumentBlock Theorem(string name, string title, string content) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(content))), DescribeRole.Theorem);
}
