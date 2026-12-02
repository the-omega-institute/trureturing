using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class CountableEvolutionEnvelopeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuadraticForms/EvolutionAlgebras/CountableEvolutionEnvelope.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuadraticForms/costoya2026commutative");
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For commutative bilinear products with a countable Hamel basis, embeddability in an "
            + "algebraic evolution algebra is equivalent to finite rank of every left multiplication.",
        H("The finite-rank criterion for countable evolution envelopes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("finite-rank-necessity"),
                DeclarationHandle.Create(Prefix + "finiteRank_of_natural_basis_embedding"),
                H("Finite-rank necessity in arbitrary dimension"),
                StatementSource.FromAuthor(Disp(Necessity())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let K be any field. The two vector spaces and the target "
                        + "basis index have independent universes. Bilin and Lin denote the "
                        + "spaces of bilinear and linear maps over K, respectively. The distinct "
                        + "vectors of the Hamel basis b of V have zero product. Multiplication "
                        + "by f(x) ranges in the span of the basis squares at the finite support "
                        + "of f(x). The multiplicative injection f restricts to an injection "
                        + "of the corresponding left-multiplication ranges.")),
                    Paragraph(Text("This is the finite-support obstruction used in Remark 2.2 "
                        + "by Costoya, Fernández Ouaridi and Viruel. In their polynomial example, "
                        + "multiplication by the unit has infinite-dimensional range."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("countable-full-envelope"),
                DeclarationHandle.Create(Prefix + "exists_countable_full_envelope"),
                H("A countable envelope with the same product span"),
                StatementSource.FromAuthor(Disp(WithCountableSource(Construction()))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Evol means a commutative bilinear product with a Hamel "
                        + "basis indexed in the lowest universe whose distinct vectors have "
                        + "zero product. Sq is the linear span of all pair products, and Map "
                        + "is the linear image of a subspace. The target carrier is the "
                        + "finitely supported function space on a countable index J. For an "
                        + "infinite-dimensional source, the target has a natural basis indexed "
                        + "by the natural numbers. The inclusion of the target product span "
                        + "in the range of f makes this range an ideal.")),
                    Paragraph(Text("Enumerate a spanning sequence, padding with zero as needed. "
                        + "At each stage take a finite supplement to the next common kernel "
                        + "inside the current kernel and add a representative of the next "
                        + "spanning vector. A complement to the overlap with the previous "
                        + "stage gives a finite disjoint block. Their bases form a Hamel basis. "
                        + "Every vector in the original sequence multiplies only finitely "
                        + "many new basis vectors nontrivially, because each sufficiently late "
                        + "block belongs to its kernel. Bilinearity and finite linear "
                        + "combinations give the same property for every source vector.")),
                    Paragraph(Text("Extend the pair construction of Costoya, Fernández Ouaridi "
                        + "and Viruel, Theorem 2.1, using one diagonal slot per basis vector "
                        + "and one slot per unordered pair with nonzero mixed product. Each "
                        + "basis vector maps to its own diagonal slot and the finitely many "
                        + "incident pair slots. The diagonal slots recover the source "
                        + "coordinates. A pair slot squares to the image of the mixed product. "
                        + "A diagonal slot squares to the image of the source square after "
                        + "subtracting the incident mixed products. Thus the embedding "
                        + "preserves both diagonal and mixed products. The prescribed squares "
                        + "belong to the image of the source product span, and product "
                        + "preservation gives the reverse inclusion."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("evolution-embedding-finite-rank-criterion"),
                DeclarationHandle.Create(Prefix + "evolution_embedding_iff_finiteRank"),
                H("Algebraic embeddability if and only if finite rank"),
                StatementSource.FromAuthor(Disp(WithCountableSource(Criterion()))),
                AssessedProvenance.FromRepo(Source, Survey),
                Blocks(
                    Paragraph(Text("The forward implication uses finite-rank necessity in "
                        + "arbitrary dimension. The reverse implication constructs the "
                        + "countable envelope above. Its carrier can be taken in the field's "
                        + "universe. The countable-basis hypothesis includes finite bases "
                        + "and the empty basis.")),
                    Paragraph(Text("This gives a positive extension of the finite embedding "
                        + "theorem in the algebraic setting of Costoya, Fernández Ouaridi "
                        + "and Viruel's Question 2.3 and the third sentence of survey Question 42. "
                        + "Sufficiency here assumes a countable Hamel basis."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cfv-2026-countable-evolution-envelope"), ResolutionKind.Proved)))));

    private static Formula X(string name) => F.Id(name);
    private static Formula Named(string name) => Seq(Operatorname, Grp(X(name)));
    private static Formula Apply(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => Apply(Named(name), args);
    private static Formula Parens(Formula body) => Seq(Open, body, Close);
    private static Formula TypeAt(string level) => new Formula.Subscript(Named("Type"), X(level));
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Some(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula Instance(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Sp, body);
    private static Formula Rel(Formula a, FormulaRelationOperator op, Formula b) =>
        new Formula.Relation(a, op, b);
    private static Formula Eq(Formula a, Formula b) => Rel(a, FormulaRelationOperator.Equal, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(Parens(a), FormulaLogicOperator.Implies, b);

    private static Formula K => X("K");
    private static Formula A => X("A");
    private static Formula V => X("V");
    private static Formula J => X("J");
    private static Formula Mu => X("mu");
    private static Formula Nu => X("nu");
    private static Formula Map => X("f");
    private static Formula N => Seq(Mathbb, Grp(X("N")));
    private static Formula LowType => Named("Type");
    private static Formula Bilin(Formula space) => Call("Bilin", K, space);
    private static Formula Basis(Formula index, Formula space) => Call("Basis", index, K, space);
    private static Formula Linear(Formula space) => Call("Lin", K, A, space);
    private static Formula Range(Formula map) => Call("Range", map);
    private static Formula FinDim(Formula space) => Call("FinDim", K, space);
    private static Formula RankCondition => All("x", A, FinDim(Range(Apply(Mu, X("x")))));
    private static Formula Comm => All("x", A, All("y", A,
        Eq(Apply(Mu, X("x"), X("y")), Apply(Mu, X("y"), X("x")))));
    private static Formula Injective => Call("Inj", Map);
    private static Formula Multiplicative => All("x", A, All("y", A,
        Eq(Apply(Map, Apply(Mu, X("x"), X("y"))),
            Apply(Nu, Apply(Map, X("x")), Apply(Map, X("y"))))));
    private static Formula Natural(Formula basis, Formula index) => All("i", index, All("j", index,
        Implies(Rel(X("i"), FormulaRelationOperator.NotEqual, X("j")),
            Eq(Apply(Nu, Apply(basis, X("i")), Apply(basis, X("j"))), D(0)))));
    private static Formula VectorSpace(Formula space, Formula body) =>
        Instance(Call("AddCommGroup", space), Instance(Call("Module", K, space), body));
    private static Formula WithFieldAndSource(Formula body) =>
        All("K", TypeAt("u"), Instance(Call("Field", K), All("A", TypeAt("v"), VectorSpace(A, body))));
    private static Formula WithCountableSource(Formula body) => WithFieldAndSource(
        All("I", TypeAt("w"), Instance(Call("Countable", X("I")),
            All("b", Basis(X("I"), A), All("mu", Bilin(A), Implies(Comm, body))))));

    private static Formula Necessity()
    {
        var premises = Implies(Natural(X("b"), J),
            All("f", Linear(V), Implies(Injective, Implies(Multiplicative, RankCondition))));
        return WithFieldAndSource(All("V", TypeAt("w"), VectorSpace(V,
            All("J", TypeAt("z"), All("b", Basis(J, V),
                All("mu", Bilin(A), All("nu", Bilin(V), premises)))))));
    }

    private static Formula Construction()
    {
        var target = Call("Finsupp", J, K);
        var sqTarget = Call("Sq", Nu);
        var squareImage = Eq(sqTarget, Call("Map", Map, Call("Sq", Mu)));
        var ideal = Rel(sqTarget, FormulaRelationOperator.SubsetOf, Range(Map));
        var infinite = Implies(Seq(Neg, Sp, FinDim(A)),
            Some("e", Basis(N, target), Natural(X("e"), N)));
        var envelope = And(Call("Evol", Nu),
            And(Injective, And(Parens(Multiplicative), And(squareImage, And(ideal, Parens(infinite))))));
        return Implies(RankCondition, Some("J", LowType,
            Instance(Call("Countable", J), Some("nu", Bilin(target), Some("f", Linear(target), envelope)))));
    }

    private static Formula Criterion()
    {
        var embedding = Some("V", TypeAt("u"), VectorSpace(V,
            Some("nu", Bilin(V), Some("f", Linear(V),
                And(Call("Evol", Nu), And(Injective, Parens(Multiplicative)))))));
        return new Formula.Logic(Parens(embedding), FormulaLogicOperator.Iff, Parens(RankCondition));
    }
}
