using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic.FractalExcitation;

internal sealed class FractalExcitationWeightBoundsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S1/Dynamics/Symbolic/FractalExcitation/WeightBounds.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SpinModels/perkovicplacke2026linearconstraints");

    private static Formula Id(string name) => F.Id(name);
    private static Formula Line(params Formula[] parts) =>
        Seq([.. parts.SelectMany((part, i) => i == 0 ? new[] { part } : new[] { Sp, part })]);

    private static Formula Call(string name, params Formula[] arguments) =>
        Seq(Operatorname, Grp(Id(name)), Open,
            Seq([.. arguments.SelectMany((argument, i) =>
                i == 0 ? new[] { argument } : new[] { Comma, Sp, argument })]), Close);

    private static Formula Pow(Formula x, Formula y) => Seq(x, Caret, Grp(y));
    private static Formula Mul => Cdot;

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite-support Laurent convolution gives a lower weight bound for every preimage and a complementary upper bound for the chosen family.",
        H("Flip counts for Laurent-polynomial excitations"),
        Blocks(
            Paragraph(Text("Work over the additive monoid algebra of Z² with coefficients in ZMod 2. The q input and m output components are finitely supported signed Laurent polynomials. The columns H(Pi.single i 1) determine the linear map. Their largest max-norm exponent displacement, with a minimum of one, is the radius a. Folding the labelled support over pairs of sites gives the spatial diameter D of e.")),
            Paragraph(Text("Put n = 2ʳ and t = |supp f|. Frobenius gives the sum of the monomials at n times the exponents of f. Any two distinct translated copies of e are at spatial distance at least n − D. A single input term has output diameter at most 2a. An isolated translated copy of e has no preimage, since multiplying by the inverse translation would give a preimage of e.")),
            Describe.Lean(
                DescribeId.Create("fractal-generator"),
                DeclarationHandle.Create(Owner + "FractalGenerator"),
                H("The fractal-generator obstruction"),
                StatementSource.FromAuthor(Disp(Line(Call("FractalGenerator", Id("H"), Id("f")), Leftrightarrow, Id("f"), Neq, D(0), Land, Exists, Id("p"), Comma, Id("e"), Comma, Call("H", Id("p")), Eq, Id("f"), Cdot, Id("e"), Land, Neg, Open, Id("e"), InMacro, Call("im", Id("H")), Close))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("This is Definition 2.4. The nonzero multiplier annihilates the class of e in the cokernel, while that class is nonzero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("nonzero-witness"),
                DeclarationHandle.Create(Owner + "nonzero_witness"),
                H("Both witness configurations are nonzero"),
                StatementSource.FromAuthor(Disp(Line(Id("e"), Neq, D(0), Land, Id("p"), Neq, D(0)))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The image includes zero, and the Laurent coefficient ring is a domain."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("two-monomials"),
                DeclarationHandle.Create(Owner + "generator_card_ge_two"),
                H("A generator has at least two monomials"),
                StatementSource.FromAuthor(Disp(Line(D(2), Le, Id("t")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every nonzero coefficient is one. A generator supported at a single exponent is a monomial, whose inverse would remove the cokernel obstruction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weight-bounds"),
                DeclarationHandle.Create(Owner + "remark_2_11_bounds"),
                H("The finite-preimage lower bound and constructed upper bound"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                    Line(Call("H", Call("E", Id("r"))), Eq, Pow(Id("f"), Id("n")), Cdot, Id("e")),
                    Line(Call("wt", Call("E", Id("r"))), Le, Call("wt", Id("p")), Mul, Pow(Id("t"), Id("r"))),
                    Line(Id("D"), Lt, Id("n"), Rightarrow, Forall, Id("Q"), Comma, Call("H", Id("Q")), Eq,
                        Pow(Id("f"), Id("n")), Cdot, Id("e"), Rightarrow, Id("n"), Le, Id("D"), Plus, D(2), Mul,
                        Id("a"), Mul, Call("wt", Id("Q")))
                ]))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The chosen configuration is f^(n−1) • p. At each induction step it becomes a sum of t translates of the preceding configuration. Counting labelled terms before cancellation gives the upper bound wt(p)tʳ. Applying the separated-block result to the actual support of any Q in the fiber gives n ≤ D + 2a wt(Q) whenever n > D."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("syndrome-weight-upper"),
                DeclarationHandle.Create(Owner + "syndrome_weight_le"),
                H("The syndrome weight is uniformly bounded"),
                StatementSource.FromAuthor(Disp(Line(Call("wt", Line(Pow(Id("f"), Id("n")), Cdot, Id("e"))), Le, Id("t"), Mul, Call("wt", Id("e"))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The syndrome is the sum of t translated copies of e. Subadditivity gives the uniform count t wt(e) even when copies overlap."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("separated-syndrome-weight"),
                DeclarationHandle.Create(Owner + "separated_syndrome_weight"),
                H("Separated translates preserve all labelled checks"),
                StatementSource.FromAuthor(Disp(Line(Id("D"), Lt, Id("n"), Rightarrow, Call("wt", Line(Pow(Id("f"), Id("n")), Cdot, Id("e"))), Eq, Id("t"), Mul, Call("wt", Id("e"))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If n > D, every output coordinate belongs to at most one translated support. The weight then equals t wt(e)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("eventual-lower-bound"),
                DeclarationHandle.Create(Owner + "weight_lower_exponential"),
                H("An exponential lower bound on the entire fiber"),
                StatementSource.FromAuthor(Disp(Line(Call("max", D(1), Line(D(2), Mul, Id("D"))), Le, Id("n"), Rightarrow, Call("H", Id("Q")), Eq, Pow(Id("f"), Id("n")), Cdot, Id("e"), Rightarrow, Id("n"), Le, D(4), Mul, Id("a"), Mul, Call("wt", Id("Q"))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("As soon as n ≥ max(1, 2D), the estimate on every preimage gives n ≤ 4a wt(Q). The range includes D = 0 and allows nonzero kernel corrections."))),
                DescribeRole.Theorem))));
}
