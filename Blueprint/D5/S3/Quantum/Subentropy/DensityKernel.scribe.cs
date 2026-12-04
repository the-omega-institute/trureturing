using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Subentropy;

internal sealed class DensityKernelDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Subentropy/DensityKernel.";
    private static Formula Q(params string[] parts)
    {
        var items = new List<Formula>();
        foreach (var part in parts) { if (items.Count > 0) items.Add(Dot); items.Add(F.Id(part)); }
        return Seq(Operatorname, Grp(Seq([.. items])));
    }
    private static Formula At(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula P(Formula f) => Seq(Open, f, Close);
    private static Formula Typed(Formula f, Formula t) => P(Seq(f, Colon, Sp, t));
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Typed(F.Id(name), type), Comma, Sp, P(body));
    private static Formula Instance(Formula type, Formula body) => Seq(OpenBracket, type, CloseBracket, Sp, body);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(P(a), FormulaBinaryOperator.Add, P(b));
    private static Formula DetFormula()
    {
        Formula reals = Seq(Mathbb, Grp(F.Id("R"))), complexes = Seq(Mathbb, Grp(F.Id("C")));
        Formula A = F.Id("A"), s = F.Id("s"), h = F.Id("h"), i = F.Id("i");
        Formula hermitian = At(Q("Matrix", "IsHermitian"), A);
        Formula scaled = Seq(s, Sp, Cdot, Sp, A);
        Formula eigenvalue = At(Q("Matrix", "IsHermitian", "eigenvalues"), h, i);
        Formula factor = Typed(Add(D(1), new Formula.Binary(s, FormulaBinaryOperator.Multiply, eigenvalue)), complexes);
        Formula product = Seq(new Formula.Subscript(Prod, Typed(i, Iota)), Sp, P(factor));
        Formula equality = new Formula.Relation(At(Q("Matrix", "det"), Add(D(1), scaled)), FormulaRelationOperator.Equal, product);
        return Seq(Forall, Sp, Typed(Iota, Q("Type")), Comma, Sp,
            Instance(At(Q("Fintype"), Iota), Instance(At(Q("DecidableEq"), Iota),
                All("A", At(Q("Matrix"), Iota, Iota, complexes), All("h", hermitian, All("s", reals, equality))))));
    }
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An integrable common bound and continuity of subentropy on the full density-matrix domain.",
        H("Density-matrix kernels and continuity"),
        Blocks(
            Paragraph(Text("All finite dimensions are allowed. Matrices are positive semidefinite with complex trace one. Their real eigenvalues are nonnegative and sum to one. Unitary diagonalization gives det(I+A/t) as the product of 1+lambda_i/t, so the determinant has positive real part whenever t>0.")),
            Describe.Lean(DescribeId.Create("det-spectral"), DeclarationHandle.Create(Owner + "det_spectral"),
                H("The affine spectral determinant"), StatementSource.FromAuthor(Disp(DetFormula())),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Entropy/datta2014subentropy")),
                Blocks(Paragraph(Text("For every finite complex Hermitian matrix and every real scalar, unitary diagonalization gives the determinant of I+sA as the product of 1+sλ over the full spectrum. No positivity, trace normalization or nonempty dimension is needed. The same formula applies to both signs of a Hermitian contraction in the fermionic Renyi determinant mixture."))), DescribeRole.Theorem),
            Item("spectral_prob", "The spectral probability vector", "A positive semidefinite finite matrix of trace one has nonnegative real eigenvalues summing to one. Positivity supplies the coordinate signs and taking real parts of the spectral trace identity supplies normalization. This interface is used by the Gaussian matrix representation."),
            Item("density_kernel_bounds", "A dimension-independent bound", "The determinant kernel is nonnegative and at most 1/(1+t)^2 for every positive t and every density matrix. The estimate follows from the sharper classical vertex bound after spectral reduction. It includes repeated eigenvalues and zero eigenvalues."),
            Item("integrable_subentropy_kernel", "Absolute integrability", "The continuous kernel on the positive half-line is dominated in absolute value by the common integrable inverse-square function. Hence its defining subentropy integral is absolutely convergent."),
            Item("continuousOn_matrixSubentropy", "Continuity at all density matrices", "The determinant is continuous in the entries, and its real part remains positive on the density domain at each positive t. Dominated convergence with the common function 1/(1+t)^2 gives continuity of Q on the full set of positive trace-one matrices, including its boundary."))));
    private static DocumentBlock.Describe Item(string name, string title, string text) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()), DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Entropy/datta2014subentropy")),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);
}
