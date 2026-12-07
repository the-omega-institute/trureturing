using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.CyclicDifferenceSets;

internal sealed class DoublingChainDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/CyclicDifferenceSets/DoublingChain";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Doubling counts and the small-order obstruction.",
        H("Doubling counts and the small-order obstruction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("unique-cyclic-doubling-translate"),
                DeclarationHandle.Create(Module + ".existsUnique_double_shift_cyclic"),
                H("Doubling counts and the small-order obstruction"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/ArithUnits/alexeevmixon2025forbiddensidon")),
                Blocks(
                    Paragraph(Text("R(q) is the residue ring modulo q² + q + 1. Perfect(D) means that each nonzero residue has exactly one ordered representation as a difference of members of D. Counting such pairs gives k = |D| = q + 1.")),
                    Paragraph(Text("Let c(z) count x in D such that 2x − z is also in D. The sum of c(z) is k². The sum of c(z)(c(z) − 1) is k(k − 1) because every ordered pair of distinct first coordinates determines the unique ordered difference equal to twice their difference. Doubling is invertible because the modulus is odd.")),
                    Paragraph(Text("For z in D, uniqueness of differences gives c(z) = 1. For z outside D, the involution sending x to a in the unique representation z − x = a − b has exactly c(z) fixed points. This is the fixed-point involution used in Alexeev–Mixon §3. Hence c(z) has the parity of k outside D.")),
                    Paragraph(Text("At odd order, each c(z) outside D is even and satisfies c(z)(c(z) − 1) ≥ c(z). The two totals outside D are equal, so every such c(z) is 0 or 2. At even order, each c(z) is positive. The inequalities c(z)(c(z) − 1) ≤ k(c(z) − 1) sum to equality, so there is a unique s with c(s) = k and all other counts equal 1. Thus 2D = D + s. The first multiplier theorem, as stated in Gordon Theorem 2, already gives existence of this affine relation at even order. The formal proof derives it from the counts, and applies the frozen affine_multiplier_conjugacy theorem with shift and center both equal to s to obtain closure of D − s under doubling.")),
                    Paragraph(Text("An image containing the four distinct marks has c(0) ≥ 3 from the adjacent pairs (1,2), (2,4), and (4,8). Consequently q is even and s = 0 in that image. At q = 2 the marks 1 and 8 coincide modulo 7. At q = 4 the orbit segment 1, 2, 4, 8, 16, 11 modulo 21 would give six members when only five are possible.")),
                    Paragraph(Text("At q = 6, the modulus is 43 and the set has seven members. Since s = 0, repeated doubling of 1 forces 1, 2, 4, 8, 16, 32, 21, and 42 into the set. These eight residues are distinct, which contradicts the cardinality seven."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var q = F.Id("q");
        var d = F.Id("D");
        var R = Call("R", q);
        return Disp(Seq(Bind(Forall, "q", Naturals), D(2), Sp, Le, Sp, q, Sp, Rightarrow, Sp,
            Bind(Forall, "D", Call("Finset", R)), Call("Perfect", d), Sp, Land, Sp,
            Call("Even", q), Sp, Rightarrow, Sp, Exists, Bang, Sp, F.Id("s"), Sp,
            InMacro, Sp, R, Comma, Sp, Call("Image", d, Seq(F.Id("x"), Sp, Mapsto, Sp,
            D(2), Sp, Cdot, Sp, F.Id("x"), Sp, Minus, Sp, F.Id("s"))), Sp, Eq, Sp, d));
    }

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Bind(Formula quantifier, string name, Formula type) =>
        Seq(quantifier, Sp, F.Id(name), Sp, InMacro, Sp, type, Comma, Sp);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

}
