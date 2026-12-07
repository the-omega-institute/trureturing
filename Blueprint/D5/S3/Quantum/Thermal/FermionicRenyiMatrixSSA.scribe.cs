using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Thermal;

internal sealed class FermionicRenyiMatrixSSADocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Thermal/FermionicRenyiMatrixSSA";
    private static LibraryNoteRef Source => LibraryNoteRef.Create("D5/L/Entropy/camilolandieliens2019renyissa");
    private static Formula X(string s) => s switch { "α" => Alpha, "ι" => Iota, _ => F.Id(s) };
    private static Formula Q(params string[] parts)
    {
        var items = new List<Formula>();
        foreach (var part in parts) { if (items.Count > 0) items.Add(Dot); items.Add(F.Id(part)); }
        return Seq(Operatorname, Grp(Seq([.. items])));
    }
    private static Formula At(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Local(string s, params Formula[] args) => At(Q(s), args);
    private static Formula P(Formula f) => Seq(Open, f, Close);
    private static Formula Typed(Formula f, Formula t) => P(Seq(f, Colon, Sp, t));
    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Complexes => Seq(Mathbb, Grp(F.Id("C")));
    private static Formula MatrixType => At(Q("Matrix"), Iota, Iota, Complexes);
    private static Formula All(string s, Formula t, Formula b) => Seq(Forall, Sp, Typed(X(s), t), Comma, Sp, P(b));
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(P(a), FormulaLogicOperator.Implies, P(b));
    private static Formula And(Formula a, Formula b) => new Formula.Logic(P(a), FormulaLogicOperator.And, P(b));
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula LE(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula LT(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(P(a), FormulaBinaryOperator.Add, P(b));
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(P(a), FormulaBinaryOperator.Subtract, P(b));
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(P(a), FormulaBinaryOperator.Multiply, P(b));
    private static Formula Div(Formula a, Formula b) => new Formula.Fraction(a, b);
    private static Formula Union(Formula a, Formula b) => Seq(P(a), Sp, Cup, Sp, P(b));
    private static Formula LambdaOf(string s, Formula t, Formula b) => Seq(LambdaLower, Sp, Typed(X(s), t), Sp, Mapsto, Sp, P(b));
    private static Formula Log(Formula a) => At(Q("Real", "log"), a);
    private static Formula Herm(Formula a) => At(Q("Matrix", "IsHermitian"), a);
    private static Formula PSD(Formula a) => At(Q("Matrix", "PosSemidef"), a);
    private static Formula Instance(Formula type, Formula body) => Seq(OpenBracket, type, CloseBracket, Sp, body);
    private static Formula Generic(Formula body) => All("ι", Q("Type"),
        Instance(At(Q("Fintype"), Iota), Instance(At(Q("DecidableEq"), Iota), body)));
    private static Formula Indices(Formula body) => All("ι", Q("Type"), Instance(At(Q("DecidableEq"), Iota), body));
    private static Formula Orders(Formula b) => All("α", Reals, Imp(LT(D(0), Alpha), Imp(LT(Alpha, D(1)), b)));
    private static Formula Ioo => At(Q("Set", "Ioo"), Typed(D(0), Reals), D(1));
    private static Formula Integral(Formula f) => Seq(new Formula.Subscript(Int,
        Seq(Typed(X("x"), Reals), Sp, InMacro, Sp, Ioo)), Sp, P(f), Thin, F.Id("d"), X("x"));
    private static Formula Weight => At(Q("D5", "S3", "Quantum", "Analysis", "FermionicRenyiStieltjes", "PositiveKernel", "renyiWeight"), Alpha, X("x"));
    private static Formula Entropy(Formula a) => Local("spectralEntropy", Alpha, a);
    private static Formula Principal(Formula a, Formula s)
    {
        Formula subtype = At(Q("Subtype"), LambdaOf("i", Iota,
            new Formula.Relation(X("i"), FormulaRelationOperator.MemberOf, s)));
        Formula inclusion = Typed(Q("Subtype", "val"), Seq(P(subtype), Sp, Rightarrow, Sp, Iota));
        return At(Q("Matrix", "submatrix"), a, inclusion, inclusion);
    }
    private static Formula On(Formula s) => Entropy(Principal(X("H"), s));
    private static Formula ContractionDefinition() => All("ι", Q("Type"), Instance(At(Q("DecidableEq"), Iota),
        All("H", MatrixType, Eq(Local("IsContraction", X("H")),
            And(Herm(X("H")), And(PSD(Add(D(1), X("H"))), PSD(Sub(D(1), X("H")))))))));
    private static Formula EntropyDefinition()
    {
        Formula h = Herm(X("H"));
        Formula ev = At(Q("Matrix", "IsHermitian", "eigenvalues"), X("h"), X("i"));
        Formula mode = At(Q("D5", "S3", "Quantum", "Analysis", "FermionicRenyiStieltjes", "PositiveKernel", "renyiFunction"), Alpha, ev);
        Formula sum = Seq(new Formula.Subscript(Sum, Typed(X("i"), Iota)), Sp, P(mode));
        Formula conditional = At(Q("dite"), h, LambdaOf("h", h, Mul(Div(D(1), D(2)), sum)),
            At(Q("Function", "const"), new Formula.Not(P(h)), Typed(D(0), Reals)));
        return Generic(All("α", Reals, All("H", MatrixType, Eq(Entropy(X("H")), conditional))));
    }
    private static Formula PencilDefinition()
    {
        Formula scaled = Seq(Typed(X("x"), Reals), Sp, Cdot, Sp, X("H"));
        Formula LogDet(Formula a) => Log(At(Q("Complex", "re"), At(Q("Matrix", "det"), a)));
        return Generic(All("H", MatrixType, All("x", Reals, Eq(Local("logPencil", X("H"), X("x")),
            Add(LogDet(Add(D(1), scaled)), LogDet(Sub(D(1), scaled)))))));
    }
    private static Formula Mixture()
    {
        Formula f = Mul(Weight, Local("logPencil", X("H"), X("x")));
        Formula integrable = At(Q("MeasureTheory", "IntegrableOn"), LambdaOf("x", Reals, f), Ioo, Q("MeasureTheory", "volume"));
        Formula card = At(Q("Fintype", "card"), Iota);
        return Generic(All("H", MatrixType, Imp(Local("IsContraction", X("H")), Orders(And(integrable,
            Eq(Entropy(X("H")), Add(Mul(Div(card, D(2)), Log(D(2))), Mul(Div(D(1), D(2)), Integral(f)))))))));
    }
    private static Formula SSA()
    {
        Formula A = X("A"), B = X("B"), C = X("C");
        Formula sets = At(Q("Finset"), Iota);
        Formula inequality = LE(Add(On(Union(Union(A, B), C)), On(B)), Add(On(Union(A, B)), On(Union(B, C))));
        return Indices(All("H", MatrixType, Imp(Local("IsContraction", X("H")),
            All("A", sets, All("B", sets, All("C", sets,
                Imp(At(Q("Disjoint"), A, B), Imp(At(Q("Disjoint"), A, C),
                    Imp(At(Q("Disjoint"), B, C), Orders(inequality))))))))));
    }
    private static DocumentBlock.Describe Description(string id, string decl, string title, Formula formula, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + decl), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strong subadditivity of the binary spectral Renyi entropy for every finite Hermitian contraction at orders strictly between zero and one.",
        H("Fermionic matrix Renyi strong subadditivity"), Blocks(
            Paragraph(Text("The matrix theorem applies to arbitrary dimensions and pairwise disjoint principal index sets. It requires no simultaneous diagonalization of different restrictions. The scalar entropy convention is that of Camilo, Landi and Eliëns, Section IV.2. Identifying the resulting spectral functional with the density-operator entropy of a Gaussian CAR state is a further correspondence; the theorem here concerns the full matrix step. Orders zero and one are excluded.")),
            Description("contraction", "IsContraction", "Hermitian contractions", ContractionDefinition(),
                "The two positive semidefinite endpoint matrices express the order interval −I≤H≤I. The Hermitian eigenvector equations give −1≤λ≤1. Injective principal restriction preserves both endpoint matrices and Hermiticity. Equality at either endpoint is permitted.", DescribeRole.Definition),
            Description("entropy", "spectralEntropy", "The binary spectral entropy", EntropyDefinition(),
                "The functional is half the sum of the binary mode function over the entire spectrum, and is zero for a non-Hermitian input. For a spectrum paired as ±λ, evenness of the scalar function makes this one binary entropy per pair. The matrix proof does not assume this pairing or assert a physical realization.", DescribeRole.Definition),
            Description("pencil", "logPencil", "Two logarithmic determinant pencils", PencilDefinition(),
                "For 0≤x<1 the matrices I+xH and I−xH are positive definite: each is a convex combination of the positive identity and one positive semidefinite endpoint. Subentropy.DensityKernel.det_spectral gives their determinants as the products of 1+xλ and 1−xλ. Positivity permits the real logarithms to combine into the sum of log(1−λ²x²).", DescribeRole.Definition),
            Description("mixture", "entropy_mixture", "An integrable positive determinant mixture", Mixture(),
                "Apply PositiveKernel.stieltjes_representation to each eigenvalue and interchange the finite sum and the integral. The scalar integrability theorem includes λ=±1, so the logarithmic singularity at the excluded endpoint x=1 is integrable. The factor one half normalizes the entire spectrum, and the constant is half the dimension times log 2.", DescribeRole.Theorem),
            Description("ssa", "strong_subadditivity", "Strong subadditivity on principal index sets", SSA(),
                "Apply GaussianRenyiStrongSubadditivity.log_koteljanskii directly to each of the two common global positive definite pencils. Their principal blocks are exactly the pencils of the principal restrictions of H. Add the two inequalities, multiply by the positive scalar density, and integrate. The integrals are finite by the mixture theorem, including pure modes. Disjointness makes the dimension constants cancel. The empty principal determinant is one and the empty entropy sum is zero, so empty sets need no exception.", DescribeRole.Theorem))));
}
