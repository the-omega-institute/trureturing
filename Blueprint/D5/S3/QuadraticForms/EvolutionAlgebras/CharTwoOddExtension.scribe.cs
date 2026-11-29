using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class CharTwoOddExtensionDocument : IScribeDocumentDefinition
{
    private const string Result = "D5/S3/QuadraticForms/EvolutionAlgebras/CharTwoOddExtension.exists_perfect_evolution_algebra";
    private static readonly LibraryNoteRef Survey = LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");
    private static readonly LibraryNoteRef Quotient = LibraryNoteRef.Create("D5/L/QuadraticForms/lyubichtsukerman2014idempotents");

    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(Name(name), [.. args]);
    private static Formula Parens(Formula body) => Seq(Open, body, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Instance(Formula type, Formula body) => Seq(OpenBracket, type, CloseBracket, Sp, body);
    private static Formula Equal(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Less(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula And(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula ImpliesFormula(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);

    private static Formula Statement()
    {
        var k = F.Id("K");
        var l = F.Id("L");
        var mu = F.Id("mu");
        var a = F.Id("a");
        var x = F.Id("x");
        var degree = Call("finrank", k, l);
        var kernel = Call("ker", Call("trace", k, l));
        var dimension = Call("finrank", k, kernel);
        var multiplication = Call("LinearMap", k, kernel, Call("LinearMap", k, kernel, kernel));
        var productSquare = new Formula.Apply(mu, [x, x]);
        var fieldSquare = All("x", kernel,
            Equal(Call("val", productSquare), new Formula.Power(Call("val", x), D(2))));
        var scalarMultiple = new Formula.Binary(a, FormulaBinaryOperator.Multiply, x);
        var scalarLaw = All("a", k, All("x", kernel, new Formula.Logic(
            Equal(productSquare, scalarMultiple), FormulaLogicOperator.Iff, Equal(x, D(0)))));
        var product = Some("mu", multiplication, And(Call("IsEvolutionAlgebra", mu),
            And(Equal(Call("square", mu), Name("top")), And(Parens(fieldSquare), Parens(scalarLaw)))));
        var dimensionTarget = new Formula.Binary(degree, FormulaBinaryOperator.Subtract, D(1));
        var conclusion = And(Equal(dimension, dimensionTarget), And(Less(D(0), dimension), Parens(product)));
        var hypotheses = And(Call("Odd", degree), Less(D(1), degree));
        var body = ImpliesFormula(Parens(hypotheses), Parens(conclusion));
        body = Instance(Call("CharP", k, D(2)), body);
        body = Instance(Call("Algebra", k, l), body);
        body = Instance(Call("Field", l), body);
        body = Instance(Call("Field", k), body);
        return All("K", Name("Type"), All("L", Name("Type"), body));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In characteristic two, an extension of odd degree d greater than one has a perfect evolution product on its trace kernel. "
            + "Its square agrees with the field square, and zero is the only vector whose square equals a given base-field scalar multiple of itself.",
        H("Perfect evolution algebras from odd-degree extensions in characteristic two"), Blocks(
            Describe.Lean(DescribeId.Create("exists-perfect-evolution-algebra"), DeclarationHandle.Create(Result),
                H("The characteristic-two case of Conjecture 1"), StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(Survey, Quotient), Blocks(
                    Paragraph(Text("Let K have characteristic two and let L be an extension with odd finrank d greater than one. "
                        + "Positive finrank gives finite dimensionality. The inseparable degree is a power of two dividing d, "
                        + "so it is one and the extension is separable. "
                        + "The trace takes 1 to 1, so its kernel has dimension d minus one, which is positive. "
                        + "The product is a K-linear map into K-linear endomorphisms of this kernel. "
                        + "IsEvolutionAlgebra asserts commutativity and the existence of a basis with zero mixed products. "
                        + "The square is the span of all pair products, and top denotes the whole kernel. "
                        + "The notation val includes a trace-kernel element into L, and the dot denotes scalar multiplication.")),
                    Paragraph(Text("Lyubich and Tsukerman construct an idempotent-free quotient by the ground field in section 3, equations (3.1) and (3.2). "
                        + "With the trace projection, the quotient is identified with the trace kernel. "
                        + "Trace commutes with squaring in characteristic two, so the quotient square at a trace-zero representative is its field square.")),
                    Paragraph(Text("Choose a basis of the trace kernel and define a bilinear product by setting all mixed basis products to zero "
                        + "and each basis square equal to its field square. In characteristic two, squaring any linear combination "
                        + "under this product agrees with field squaring. Separability gives linear independence of the basis squares "
                        + "over K by the Mathlib theorem LinearIndependent.map_pow_expChar_pow_of_isSeparable. "
                        + "There are as many basis squares as the dimension of the trace kernel, so they span it and the product is perfect.")),
                    Paragraph(Text("If the square of a nonzero trace-zero element equals a scalar multiple of itself, "
                        + "cancellation in L identifies the element with that scalar in L. Its trace is the scalar, since the trace of 1 is 1. "
                        + "The scalar must therefore be zero. Taking the scalar to be 1 gives the zero-only idempotent assertion.")),
                    Paragraph(Text("Kaygorodov, Martín González and Viruel give the cubic case in Theorem 18(2). "
                        + "This proves the characteristic-two case of their Conjecture 1 for every odd extension degree greater than one, "
                        + "with the dimension fixed by the given extension."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kaygorodov-martin-gonzalez-viruel-2026-char-two-odd-extensions"),
                    ResolutionKind.Proved))), []));
}
