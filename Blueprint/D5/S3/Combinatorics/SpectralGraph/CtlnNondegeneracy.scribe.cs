using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class CtlnNondegeneracyDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/SpectralGraph/CtlnNondegeneracy.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/liu2026unbounded");

    public DocumentDefinition Create()
    {
        var q = F.Id("q");
        var e = Varepsilon;
        var one = D(1);
        var zero = D(0);
        var identity = F.Id("I");
        var ones = Seq(Mathbf, Grp(one));
        var allOnes = F.Id("J");
        var n = F.Id("N");
        var a = F.Id("A");
        var matrix = Apply(a, e);
        var support = F.Id("s");
        var j = F.Id("j");
        var size = F.Id("m");
        var block = new Formula.Subscript(F.Id("B"), support);
        var replacement = new Formula.Power(block, new Formula.Apply(ones, [j]));
        var atTest = Add(one, q);
        var oneMinus = Subtract(one, e);
        var delta = new Formula.Fraction(Multiply(q, e), oneMinus);
        var normalDet = NotEqual(Det(block), zero);
        var replacementDet = NotEqual(Det(replacement), zero);
        var nondegenerate = Seq(Operatorname, Grp(F.Id("Nondegenerate")));
        var goodParameter = Apply(nondegenerate, matrix);
        var unitInterval = Interval(zero, one);
        var left = F.Id("a");
        var right = F.Id("b");
        var subinterval = Interval(left, right);

        return DocumentDefinition.Create(ScribeNode.Create(
            "Nondegeneracy on every open interval at a fixed legal CTLN inhibition ratio.",
            H("Fixed-ratio CTLN nondegeneracy"),
            Blocks(
                Paragraph(Text("The real matrix N is indexed by a finite set. For a CTLN graph it has zero diagonal and binary entries, with a one at row i and column j for a missing arc from j to i. The finite-exception argument of Section 2, Lemma 2.1 works for any real N.")),
                Describe.Lean(DescribeId.Create("ctln-fixed-ratio-matrix"),
                    DeclarationHandle.Create(Owner + "ctlnMatrix"), H("Matrix at fixed ratio"),
                    StatementSource.FromAuthor(Disp(Equal(matrix, Add(
                        Add(Multiply(e, identity), Multiply(oneMinus, allOnes)),
                        Multiply(Add(delta, e), n))))),
                    AssessedProvenance.FromLiterature(Source),
                    Blocks(Paragraph(Text("I is the identity and J is the all-ones matrix. Along "),
                        Math(Equal(DeltaLower, delta)), Text(", the ratio "),
                        Math(Equal(new Formula.Fraction(Multiply(DeltaLower, oneMinus), e), q)),
                        Text(" is exact for "), Math(Seq(zero, Sp, Lt, Sp, e, Sp, Lt, Sp, one)),
                        Text(". On this interval the CTLN conditions "),
                        Math(Seq(zero, Sp, Lt, Sp, DeltaLower, Sp, Land, Sp,
                            e, Sp, Lt, Sp, new Formula.Fraction(DeltaLower, Add(one, DeltaLower)))),
                        Text(" reduce to "), Math(Seq(one, Sp, Lt, Sp, q)),
                        Text(". Indeed the second inequality is equivalent to "),
                        Math(Seq(e, Sp, Lt, Sp, Multiply(DeltaLower, oneMinus))),
                        Text(" when delta is positive."))),
                    DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("ctln-nondegenerate"),
                    DeclarationHandle.Create(Owner + "Nondegenerate"), H("Principal and replacement determinants"),
                    StatementSource.FromAuthor(Disp(Seq(
                        Apply(nondegenerate, a), Sp, Iff, Sp, Forall, Sp,
                        support, Sp, Neq, Sp, Emptyset, Comma, Sp,
                        Open, normalDet, Sp, Land, Sp, Forall, Sp, j, Sp, InMacro, Sp, support, Comma, Sp,
                        replacementDet, Close))),
                    AssessedProvenance.FromLiterature(Source),
                    Blocks(Paragraph(Text("For each nonempty set s, "), Math(block),
                        Text(" is the principal block on s and "), Math(replacement),
                        Text(" replaces its column j by "), Math(ones), Text("."))),
                    DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("ctln-finite-degenerate-parameters"),
                    DeclarationHandle.Create(Owner + "finite_degenerate_parameters"), H("Finitely many exceptional parameters"),
                    StatementSource.FromAuthor(Disp(Apply(Seq(Operatorname, Grp(F.Id("Finite"))),
                        Seq(OpenBrace, e, Sp, InMacro, Sp, unitInterval, Sp, Mid, Sp, Neg, Sp,
                            goodParameter, CloseBrace)))),
                    AssessedProvenance.FromLiterature(Source),
                    Blocks(
                        Paragraph(Text("Fix q greater than one. For each nonempty principal block, multiply the matrix by "),
                            Math(oneMinus), Text(" to obtain polynomial entries. A replaced column must also be scaled to "),
                            Math(Multiply(oneMinus, ones)), Text(". For a block of size m, both cleared determinants then acquire the factor "),
                            Math(new Formula.Power(oneMinus, size)), Text(" at each epsilon distinct from one.")),
                        Paragraph(Text("At the algebraic test point "), Math(Equal(e, atTest)),
                            Text(", outside the legal interval, the coefficient of N cancels and the block is "),
                            Math(Subtract(Multiply(atTest, identity), Multiply(q, allOnes))),
                            Text(". For a block of size m, its row sum is "),
                            Math(Subtract(one, Multiply(Subtract(size, one), q))),
                            Text(". This is one for a singleton and negative for larger blocks. The other eigenvalue is "),
                            Math(atTest),
                            Text(" on the zero-sum space. The block is therefore invertible, and its solution at uniform input is the constant vector given by the reciprocal row sum. Cramer's rule gives a nonzero determinant for every replacement. This makes each cleared polynomial nonzero, so their finitely many root sets have finite union."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("ctln-avoid-degenerate-parameters"),
                    DeclarationHandle.Create(Owner + "exists_nondegenerate_in_Ioo"), H("Avoiding the exceptional set"),
                    StatementSource.FromAuthor(Disp(Seq(Exists, Sp, e, Sp, InMacro, Sp,
                        subinterval, Comma, Sp, goodParameter))),
                    AssessedProvenance.FromLiterature(Source),
                    Blocks(Paragraph(Text("Keep q greater than one fixed and take "),
                        Math(Seq(left, Sp, Lt, Sp, right)), Text(" with "),
                        Math(Seq(subinterval, Sp, Subseteq, Sp, unitInterval)),
                        Text(". The interval is infinite, so it contains an epsilon outside the finite exceptional set at that exact ratio."))),
                    DescribeRole.Theorem))));
    }

    private static Formula Interval(Formula left, Formula right) => Seq(Open, left, Comma, Sp, right, Close);
    private static Formula Det(Formula matrix) => Apply(Seq(Operatorname, Grp(F.Id("det"))), matrix);

    private static Formula Apply(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);
}
