using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.Unistochastic;

internal sealed class DoublyCirculantMonoidDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumBounds/rajchelkorzekwapuchalazyczkowski2021birkhoff");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The doubly circulant unistochastic set fails closure under squaring.",
        H("Failure of doubly circulant unistochastic closure"), Blocks(
            Describe.Lean(DescribeId.Create("monoid-conjecture"), DeclarationHandle.Create(Prefix + "claim"),
                H("The monoid conjecture"), StatementSource.FromAuthor(ClaimFormula()),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(
                    "Section IV.2 of arXiv:2101.11288v1 conjectures that doubly circulant unistochastic "
                    + "matrices form a monoid. In every positive dimension the identity and the product "
                    + "of any two members must have complex circulant unitary lifts, with membership "
                    + "defined by entrywise squared norms. The operation is ordinary matrix multiplication, "
                    + "which is associative."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("refutation"), DeclarationHandle.Create(Prefix + "result"),
                H("Refutation by a square in dimension ten"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, F.Id("claim")))),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(
                    "Let S be the cyclic shift in dimension 2m and put Q = Sᵐ. For m at least five, "
                    + "the orthogonal projections (I + Q)/2 and (I − Q)/2 give the circulant unitary "
                    + "U = (I + Q)/2 + S(I − Q)/2. Its entrywise squared norms give B. In each block "
                    + "of B² the offsets 0, 1 and 2 have weights 1/8, 1/4 and 1/8. For a putative lift, "
                    + "the row equations at lags 1 and m + 1 and at lags 2 and m + 2 give the lag-one "
                    + "and lag-two autocorrelations in each Q sector by addition and subtraction. "
                    + "These equations leave at most one nonzero coefficient in each sector. "
                    + "One of the three residues would then vanish in both sectors, contradicting "
                    + "the three positive weights. Setting m to five refutes the quantified claim."))),
                DescribeRole.Theorem, new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("rajchel-korzekwa-puchala-zyczkowski-2021-doubly-circulant-monoid"),
                    ResolutionKind.Refuted)))));

    private static Formula ClaimFormula()
    {
        Formula d = F.Id("d"), a = F.Id("A"), b = F.Id("B");
        Formula fin = Call("Fin", d);
        Formula matrix = Call("Matrix", fin, fin, Seq(Mathbb, Grp(F.Id("R"))));
        Formula positive = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, d);
        Formula identity = Seq(Open, D(1), Colon, Sp, matrix, Close);
        Formula product = Seq(Open, a, Sp, Cdot, Sp, b, Close);
        Formula closure = All(a, matrix, All(b, matrix,
            Imp(Lift(a), Imp(Lift(b), Lift(product)))));
        Formula monoid = new Formula.Logic(Lift(identity), FormulaLogicOperator.And, Parenthesize(closure));
        return Disp(Equal(F.Id("claim"), All(d, Seq(Mathbb, Grp(F.Id("N"))), Imp(positive, monoid))));
    }

    private static Formula Lift(Formula matrix) => Call("HasCirculantLift", matrix);
    private static Formula Parenthesize(Formula value) => Seq(Open, value, Close);
    private static Formula All(Formula name, Formula type, Formula body) =>
        Seq(Forall, Sp, Parenthesize(Seq(name, Colon, Sp, type)), Comma, Sp, body);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(
        Parenthesize(a), FormulaLogicOperator.Implies, Parenthesize(b));
}
