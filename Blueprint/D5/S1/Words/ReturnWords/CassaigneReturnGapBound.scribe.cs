using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.ReturnWords;

internal sealed class CassaigneReturnGapBoundDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Automata/cassaigne2008extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Return gaps and the product of Cassaigne's asymptotic invariants.",
        H("Return gaps and Cassaigne’s asymptotic product"),
        Blocks(
            Paragraph(Text(
                "For a one-sided word, the minimum gap is the least positive distance between starts of equal length-n factors. The maximum gap is taken over consecutive occurrences of a length-n factor and then over all factors. Uniform recurrence means that at each length some finite window size suffices to contain every factor of that length. UR denotes uniform recurrence and EP denotes eventual periodicity. The gap and recurrence functions are written for the displayed word u.")),
            Describe.Lean(
                DescribeId.Create("cassaigne-unbounded-four-return-gaps"),
                DeclarationHandle.Create("D5/S1/Words/ReturnWords/CassaigneReturnGapBound.unbounded_four_mul_minGap_le_maxGap"),
                H("Four minimum gaps at unbounded lengths"),
                StatementSource.FromAuthor(Disp(ForWords(Seq(
                    Call("Finite", Q("A")), Sp, Land, Sp, Call("UR", Q("u")), Sp, Land, Sp,
                    Neg, Call("EP", Q("u")), Sp, Implies, Sp,
                    All(Q("N"), Q("Nat"), Seq(
                        Exists, Sp, Q("n"), Comma, Sp, Q("N"), Sp, Leq, Sp, Q("n"), Sp,
                        Land, Sp, D(0), Sp, Lt, Sp, Q("n"), Sp, Land, Sp,
                        D(4), Sp, Cdot, Sp, Call("m", Q("n")), Sp, Leq, Sp,
                        Call("M", Seq(Q("n"), Sp, Plus, Sp, D(2))))))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For every finite alphabet and every uniformly recurrent word that is not eventually periodic, each threshold has a positive length at or beyond it where the maximum gap at length n + 2 is at least four times the minimum gap at length n. A common infinite continuation admits two distinct preceding letters. Its prefixes have a different right extension at unbounded lengths. A hypothetical upper bound below four minimum gaps forces the three resulting contexts to cycle. The offset of the context with the different right letter identifies the preceding letter from a finite right block, contradicting the two preceding letters."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cassaigne-recurrence-is-largest-return-gap"),
                DeclarationHandle.Create("D5/S1/Words/ReturnWords/CassaigneReturnGapBound.recurrenceFunction_eq"),
                H("Recurrence windows and consecutive occurrences"),
                StatementSource.FromAuthor(Disp(ForWords(Seq(
                    Call("UR", Q("u")), Sp, Implies, Sp, All(Q("n"), Q("Nat"), Seq(
                        Call("R", Q("n")), Sp, Eq, Sp,
                        Call("ENat", Seq(Q("n"), Sp, Plus, Sp, Call("M", Q("n")), Sp,
                            Minus, Sp, D(1))))))))),
                AssessedProvenance.FromLiterature(
                    LibraryNoteRef.Create("D5/L/Words/dvorakova2020complementary")),
                Blocks(Paragraph(Text(
                    "Observation 40 expresses the least covering window length as the factor length plus the longest return word length minus one. Each return word length is the distance between consecutive occurrences. Uniform recurrence at length one places every occurring letter in a fixed finite prefix, so the published finite-alphabet identity applies on the letters used by the word. With the empty factor at every start, the maximum return gap is one and the least covering window length is zero. The Lean proof gives the identity in ENat and handles the initial boundary of the one-sided word by repeating any deficient window later, where consecutive occurrences of the missed factor would force a gap larger than the maximum."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cassaigne-four-source-product"),
                DeclarationHandle.Create("D5/S1/Words/ReturnWords/CassaigneReturnGapBound.four_le_source_product"),
                H("The finite-invariant product is at least four"),
                StatementSource.FromAuthor(Disp(ForWords(Seq(
                    Call("Finite", Q("A")), Sp, Land, Sp,
                    Call("indStar", Q("u")), Sp, Lt, Sp, Infty, Sp, Land, Sp,
                    Call("rhoStar", Q("u")), Sp, Lt, Sp, Infty, Sp, Implies, Sp,
                    D(4), Sp, Leq, Sp, InvariantExcess("indStar"), Sp, Cdot, Sp,
                    InvariantExcess("rhoStar"))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For every one-sided word over a finite alphabet with both asymptotic invariants finite, the product of the two invariants after subtracting one from each is at least four. The asymptotic index uses the least positive period of each actual block, and the recurrence quotient uses the least covering window length. Finiteness of the recurrence quotient gives uniform recurrence. Finiteness of the asymptotic index excludes eventual periodicity. Least-distance repetitions bound the index from below, and longest return gaps determine the recurrence function. The tail estimates retain the shift by two before passing to the limit. The exact infimum and attainment in Cassaigne's Open Problem 1 remain open."))),
                DescribeRole.Theorem))));

    private static Formula ForWords(Formula body) =>
        All(Q("A"), Q("Type"), All(Q("u"), Seq(Q("Nat"), Sp, Rightarrow, Sp, Q("A")), body));

    private static Formula InvariantExcess(string invariant) =>
        Parenthesized(Seq(Call("toReal", Call(invariant, Q("u"))), Sp, Minus, Sp, D(1)));

    private static Formula Q(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Q(name), [.. arguments]);

    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);

    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, variable, Colon, Sp, type, Comma, Sp, body);
}
