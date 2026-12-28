using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKProofSearchDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create()
    {
        var a = F.Id("A");
        var inputs = Seq(Forall, Sp, Open, Gamma, Sp, Colon, Sp, F.Id("List"), Sp, F.Id("Ty"), Close,
            Sp, Open, a, Sp, Colon, Sp, F.Id("Ty"), Close, Comma, Sp);
        var search = Seq(Operatorname, Grp(F.Id("search")), Open, Gamma, Comma, Sp, a, Close);
        var derives = Seq(Operatorname, Grp(F.Id("Derives")), Open, Gamma, Comma, Sp, a, Close);

        return DocumentDefinition.Create(ScribeNode.Create(
            "Finite subformula saturation decides implicational derivability.",
            H("Proof search for atoms and implications"),
            Blocks(
                Paragraph(Text(
                    "The input is an ordered list of assumptions and one goal. The finite formula list contains "
                    + "all their distinct subformulas. A state is a subset of that list and a formula in it, "
                    + "where the goal belongs to the formula list and can lie outside the subset. "
                    + "For n distinct subformulas there are n times two to the n states. "
                    + "Hypothesis, implication introduction, and implication elimination mark states. "
                    + "Introduction adds the antecedent to the subset and tests the consequent. "
                    + "An antecedent already in the subset leaves the subset unchanged.")),
                Describe.Lean(DescribeId.Create("typed-sk-finite-search-iff-derives"),
                    DeclarationHandle.Create("D5/S0/Rewriting/TypedSKProofSearch.search_iff_derives"),
                    H("Finite search succeeds exactly for derivable formulas"),
                    StatementSource.FromAuthor(Disp(Seq(inputs, search, Sp, Eq, Sp, F.Id("true"), Sp,
                        Iff, Sp, derives))),
                    AssessedProvenance.FromRepo(),
                    Blocks(
                        Paragraph(Text(
                            "Start with all states pending and no marks. In each round, record the first applicable "
                            + "rule for each pending state using only earlier marks. A round that adds a mark "
                            + "removes at least one pending state. The bound by the number of states therefore "
                            + "suffices for closure. The result tests the original goal in the projected context.")),
                        Paragraph(Text(
                            "Marked states yield Hilbert derivations. Each hypothesis in the root context has "
                            + "an occurrence in the original list. A local context extended for implication "
                            + "introduction also admits the added antecedent as a hypothesis. "
                            + "Modus ponens interprets elimination, and "
                            + "the deduction theorem for K and S interprets introduction. Contexts with "
                            + "the same members admit the same derivations.")),
                        Paragraph(Text(
                            "For the converse, use the context subsets as worlds, ordered by inclusion. "
                            + "An atom is forced where its state is marked. Marks persist under context extension. "
                            + "For a subformula implication, a mark gives forcing by elimination at every "
                            + "extension. An unmarked implication has an extension that includes its antecedent "
                            + "and still leaves its consequent unmarked, by closure under introduction. "
                            + "Thus forcing agrees with marking on the subformula list. "
                            + "Every derivation in TypedSK.Derives preserves forcing, even when intermediate "
                            + "formulas lie outside the subformula list."))),
                    DescribeRole.Theorem))));
    }
}
