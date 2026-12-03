using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Algebra;

internal sealed class SekhonUltraEuclideanRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Algebra/sekhon2026euclidean");
    private static Formula R => F.Id("R");
    private static Formula Fun => F.Id("f");
    private static Formula A => F.Id("a");
    private static Formula B => F.Id("b");
    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(Name(name), [.. args]);
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula Bind(Formula x, Formula type) => Par(Seq(x, Colon, Sp, type));
    private static Formula Instance(string name, Formula x) => Seq(OpenBracket, Call(name, x), CloseBracket);
    private static Formula Arrow(Formula x, Formula y) => Seq(x, Sp, To, Sp, y);
    private static Formula ClaimFormula() => Seq(Forall, Sp, Bind(R, Seq(Name("Type"), Sp, Num(0))), Sp,
        Instance("CommRing", R), Sp, Instance("IsDomain", R), Sp,
        Bind(Fun, Arrow(Call("Nonzero", R), Nat)), Comma, Sp,
        Call("UltraEuclidean", Fun), Sp, To, Sp, Call("UltraEuclidean", Call("refinement", Fun)));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Centered support windows on binary Laurent polynomials give an ultra-Euclidean function whose refinement violates the max inequality.",
        H("The ultra-Euclidean refinement conjecture"),
        Blocks(
            Describe.Lean(DescribeId.Create("sekhon-euclidean"), DeclarationHandle.Create(Prefix + "Euclidean"),
                H("Euclidean division"), StatementSource.FromAuthor(Disp(
                    Seq(Call("Euclidean", Fun), Sp, Iff, Sp,
                        Forall, Sp, Bind(A, R), Sp, Bind(B, R), Comma, Sp, B, Sp, Neq, Sp, Num(0), Sp, To, Sp,
                        Exists, Sp, Bind(F.Id("q"), R), Sp, Bind(F.Id("r"), R), Comma, Sp,
                        A, Sp, Eq, Sp, F.Id("q"), Sp, Times, Sp, B, Sp, Plus, Sp, F.Id("r"), Sp, Land, Sp,
                        Par(Seq(F.Id("r"), Sp, Eq, Sp, Num(0), Sp, Lor, Sp,
                            Par(Seq(F.Id("r"), Sp, Neq, Sp, Num(0), Sp, Land, Sp, Call("f", F.Id("r")), Sp, Lt, Sp, Call("f", B)))))))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Definition 2.1, printed p. 2. R is a commutative ring and f takes natural values on the nonzero subtype. The proof of nonzeroness of the remainder is part of the second alternative."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sekhon-max"), DeclarationHandle.Create(Prefix + "MaxInequality"),
                H("Max inequality"), StatementSource.FromAuthor(Disp(Seq(Call("MaxInequality", Fun), Sp, Iff, Sp,
                    Forall, Sp, Bind(A, Call("Nonzero", R)), Sp, Bind(B, Call("Nonzero", R)), Comma, Sp,
                    A, Sp, Plus, Sp, B, Sp, Neq, Sp, Num(0), Sp, To, Sp, Call("f", Seq(A, Sp, Plus, Sp, B)), Le,
                    Call("max", Call("f", A), Call("f", B))))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Definition 2.8, printed p. 3. The nonzero sum is supplied with its proof of nonzeroness. UltraEuclidean is the conjunction of Euclidean and MaxInequality on the same function."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sekhon-refinement"), DeclarationHandle.Create(Prefix + "refinement"),
                H("Attained minimum over nonzero multiples"), StatementSource.FromAuthor(Disp(Seq(
                    Call("refinement", Fun, A), Sp, Eq, Sp, new Formula.Subscript(Name("min"), Seq(F.Id("c"), Sp, InMacro, Sp, Call("Nonzero", R))),
                    Sp, Call("f", Seq(A, Sp, Times, Sp, F.Id("c")))))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Definition 2.5, printed p. 3. R is an integral domain and f is a natural-valued function on its nonzero subtype. The product of two nonzero elements is nonzero. Nat.find takes the least attained value over all nonzero multipliers; one supplies existence."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sekhon-window"), DeclarationHandle.Create(Prefix + "windowValue_isLeast"),
                H("Exact least support window"), StatementSource.FromAuthor(Disp(Seq(Forall, Sp,
                    Bind(F.Id("p"), Call("Nonzero", Name("Laurent"))), Comma, Sp,
                    Call("IsLeast", Seq(OpenBrace, Bind(F.Id("n"), Nat), Sp, Mid, Sp, Call("InWindow", F.Id("p"), F.Id("n")), CloseBrace),
                        Call("windowValue", F.Id("p")))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Laurent is the Mathlib LaurentPolynomial over ZMod 2. InWindow means that every support exponent lies between lower n = −floor(n/2) and upper n = ceil(n/2), inclusive. windowValue is the least such width. Finite support gives existence and the theorem gives membership and a lower bound against every eligible width."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sekhon-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("Section 5 conjecture"), StatementSource.FromAuthor(Disp(ClaimFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Sekhon, arXiv:2604.24399v2, §5, printed p. 6. The integral domain and all natural-valued functions on its nonzero subtype are universally quantified. The ordinary Type 0 includes the infinite Laurent domain used in the refutation."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sekhon-result"), DeclarationHandle.Create(Prefix + "result"),
                H("Refutation of preservation under refinement"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, Par(ClaimFormula())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Take R = F₂[t,t⁻¹]. The nested centered support windows establish the original max inequality for all eligible pairs. For any nonzero divisor b, translating its least exponent to zero produces a monic polynomial g with constant term one and degree d at most windowValue(b). In the quotient by b, the identity g = 1 + t·g.divX makes −g.divX a representative of t⁻¹. Every Laurent class therefore has an ordinary polynomial representative.")),
                    Paragraph(Text("For an arbitrary dividend a, represent t⁻ᴸa by an ordinary polynomial with L = lower(d−1), taking natural subtraction. Divide by g and shift the remainder back by tᴸ. A unit divisor gives zero remainder. A nonzero remainder fits the centered window of width d−1, so its window value is strictly below that of b. The quotient equality gives an actual q with a = qb + r.")),
                    Paragraph(Text("Multipliers one and t⁻¹ give refined values zero on one and t. The only nonzero polynomial of window value zero is one. Evaluation at t = 1 sends every multiple of 1+t to zero, while its original window value is one. Its refined value is therefore one. The resulting 1 ≤ max(0,0) is false. Proposition 2.6 of the source remains applicable, giving strong Euclideanity of the refinement."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("sekhon-2026-ultra-euclidean-refinement"),
                    ResolutionKind.Refuted)))));
}
