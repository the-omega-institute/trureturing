using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Additive;

internal sealed class HooshmandQuestion332Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/hooshmand2026infinitesubfactors");
    private static readonly Formula Reals = Seq(Mathbb, Grp(F.Id("R")));
    private static readonly Formula Sets = Call("Set", Reals);
    private static readonly Formula A = F.Id("A");
    private static readonly Formula B = F.Id("B");
    private static readonly Formula K = F.Id("k");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Stable subindices of unbounded open real sets",
        H("Hooshmand's Question 3.32"),
        Blocks(
            Describe.Lean(DescribeId.Create("hooshmand-332-result"),
                DeclarationHandle.Create("D5/S3/Arith/Additive/HooshmandQuestion332.result"),
                H("Every positive cardinal up to aleph zero"),
                StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The rightSubfactor predicate is used with the multiplicative type tag on the real additive group. "
                    + "It requires injective addition on the product of the two member subtypes and inclusion-maximality of the second subset. "
                    + "Commutativity identifies left and right subfactors. Existence together with the common cardinality k makes the spectrum the singleton {k}, so both its infimum and supremum are k. "
                    + "A nondegenerate open interval has the cardinality of the continuum, which implies the witness is uncountable.")),
                    Paragraph(Text(
                    "For a positive natural n, exclude the nonzero integers strictly between −n and n from the difference set. "
                    + "Enumerate the rational intervals of positive radius less than one quarter lying in this complement. "
                    + "Each stage places two open intervals of the same radius at the enumerated displacement, above all earlier stages with a gap exceeding n. "
                    + "Within-stage differences avoid the forbidden set by the radius bound, symmetry and the enumerated interval condition. "
                    + "Every allowed difference is obtained by choosing two points in the stage whose rational interval contains it. "
                    + "The difference set is exactly the required complement. Any maximal direct subset is finite, and taking its minimum b puts it inside the direct block b + {0,…,n−1}. Maximality gives equality.")),
                    Paragraph(Text(
                    "For the countably infinite index, take the union of (4^j, 4^j + 1/4) over natural j. "
                    + "The first interval forces separation by at least one quarter, and the integer floor of four times each point gives an injection into the integers. "
                    + "For each natural m the difference set misses (4^m + 1/4, 3·4^m − 1/4). "
                    + "For a finite direct subset choose m with 4^m larger than the magnitudes of all its points plus one quarter. "
                    + "The point 2·4^m is a strict direct extension, since its difference from every existing point lies in the gap. "
                    + "Every maximal direct subset is therefore infinite and countable. Unions of chains of direct subsets remain direct, so Zorn's lemma gives an actual maximal subset in both constructions."))),
                DescribeRole.Theorem, openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hooshmand-2026-question-3-32"), ResolutionKind.Proved))),
        []));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Qualified(string owner, string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(owner)), Dot, Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Bind(Formula q, Formula x, Formula type, Formula body) =>
        Seq(q, Sp, Parenthesized(Seq(x, Sp, Colon, Sp, type)), Comma, Sp, body);
    private static Formula All(Formula x, Formula type, Formula body) => Bind(Forall, x, type, body);
    private static Formula Some(Formula x, Formula type, Formula body) => Bind(Exists, x, type, body);
    private static Formula And(Formula x, Formula y) =>
        new Formula.Logic(Parenthesized(x), FormulaLogicOperator.And, Parenthesized(y));
    private static Formula Imp(Formula x, Formula y) =>
        new Formula.Logic(Parenthesized(x), FormulaLogicOperator.Implies, Parenthesized(y));
    private static Formula Rel(Formula x, FormulaRelationOperator op, Formula y) =>
        new Formula.Relation(x, op, y);

    private static Formula ResultFormula()
    {
        var t = F.Id("t");
        var a = F.Id("a");
        var l = F.Id("l");
        var u = F.Id("u");
        var alephZero = new Formula.Subscript(Seq(Operatorname, Grp(F.Id("aleph"))), D(0));
        var subfactor = Call("rightSubfactor", A, B);
        var unbounded = All(t, Reals, Some(a, Reals,
            And(Rel(a, FormulaRelationOperator.MemberOf, A), Rel(t, FormulaRelationOperator.LessThan, a))));
        var interval = Some(l, Reals, Some(u, Reals,
            And(Rel(l, FormulaRelationOperator.LessThan, u),
                Rel(Call("Ioo", l, u), FormulaRelationOperator.SubsetOf, A))));
        var allMaximal = All(B, Sets, Imp(subfactor,
            Rel(Qualified("Cardinal", "mk", B), FormulaRelationOperator.Equal, K)));
        var existsMaximal = Some(B, Sets, subfactor);
        var witness = Some(A, Sets, And(Call("IsOpen", A), And(unbounded,
            And(Seq(Neg, Sp, Parenthesized(Call("Countable", A))),
                And(interval, And(existsMaximal, allMaximal))))));
        return All(K, Seq(Operatorname, Grp(F.Id("Cardinal"))),
            Imp(Rel(D(1), FormulaRelationOperator.LessThanOrEqual, K),
                Imp(Rel(K, FormulaRelationOperator.LessThanOrEqual, alephZero), witness)));
    }
}
