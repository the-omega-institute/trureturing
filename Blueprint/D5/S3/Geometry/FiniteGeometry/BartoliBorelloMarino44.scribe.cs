using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class BartoliBorelloMarino44Document : IScribeDocumentDefinition
{
    private const string Result = "D5/S3/Geometry/FiniteGeometry/BartoliBorelloMarino44.result";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/bartoliborellomarino2024saturatinglinearsets");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A difference of Frobenius powers gives a new class of minimum-rank saturating systems.",
        H("Bartoli–Borello–Marino Question 4.4"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("bartoli-borello-marino-question-44"),
                DeclarationHandle.Create(Result),
                H("A minimum-rank system outside the Moore classes"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let F be a finite field of odd order q and let E be a degree-five extension. "
                        + "In the display, Cov with index r means that every vector lies in the E-span of "
                        + "at most r vectors of the indicated F-subspace. The system U consists of "
                        + "(x, x^q−x^(q^4), a, b) with x in E and a,b in F.")),
                    Paragraph(Text("The first three clauses give dimension 7 and saturation rank exactly two. "
                        + "The fourth compares U with every two-covering F-subspace V of E⁴. "
                        + "A projective point set L is the set of E-rays of its nonzero vectors. "
                        + "The final clause applies to every E-automorphism σ and invertible "
                        + "σ-semilinear transformation T in four coordinates, with T acting on E-rays.")),
                    Paragraph(Text("The comparison set L with index s comes from the graph of x ↦ x^(q^s) "
                        + "with two free F-coordinates. In degree five, s=1 is Theorem 2.1 and the four "
                        + "values 1 through 4 exhaust Remark 2.2. The case q=3 answers the existential question.")),
                    Paragraph(Text("The norm makes the difference graph scattered and gives complementary "
                        + "scalar copies for saturation. Rescalings and one shear give the dimension lower bound. "
                        + "The size of the first-coordinate projective line forces its preservation. "
                        + "Subtracting representatives in one quotient fiber gives an injective graph block. "
                        + "Comparing the five Frobenius coefficients then forces its second column to vanish."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("bartoli-borello-marino-2024-question-4-4"), ResolutionKind.Proved)))));

    private static Formula Id(string name) => FormulaDsl.Id(name);
    private static Formula Named(string name) => Seq(Operatorname, Grp(Id(name)));
    private static Formula App(Formula function, params Formula[] args) =>
        new Formula.Apply(function, [.. args]);
    private static Formula Sub(Formula value, Formula index) => Seq(value, Underscore, Grp(index));
    private static Formula Dim(Formula value) => App(Sub(Named("dim"), Id("F")), value);
    private static Formula Cover(byte rank, Formula value) => App(Sub(Named("Cov"), D(rank)), value);

    private static Formula Statement()
    {
        Formula u = Id("U");
        Formula v = Id("V");
        Formula minimum = Seq(Forall, Sp, v, Comma, Sp, Cover(2, v), Sp, Rightarrow, Sp,
            Dim(u), Sp, Le, Sp, Dim(v));
        Formula image = App(Id("T"), Sub(Id("L"), u));
        Formula inequivalence = Seq(Forall, Sp, Id("s"), Comma, Sp, Id("T"), Comma, Sp,
            Neg, Open, image, Sp, Subseteq, Sp, Sub(Id("L"), Id("s")), Close);
        return Seq(Dim(u), Sp, Eq, Sp, D(7), Sp, Land, Sp,
            Cover(2, u), Sp, Land, Sp, Neg, Cover(1, u), Sp, Land, Sp,
            Open, minimum, Close, Sp, Land, Sp, Open, inequivalence, Close);
    }
}
