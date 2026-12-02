using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviTransverseCubeFibersDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTransverseCubeFibers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Transverse cube-fiber accounting",
        H("Transverse cube-fiber accounting"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("johnson-ravi-transverse-cube-fibers"),
                DeclarationHandle.Create(Module + ".with_transverse_cube_fibers"),
                H("Deficits across affine four-dimensional fibers"),
                StatementSource.FromAuthor(Disp(TransferStatement())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let n and s be natural numbers, S and B finite subsets of the n-dimensional "
                    + "ternary space, and u, v, w and z ambient vectors. Let q be the deficit of z "
                    + "on B. Horizontal(S,u,v,w) says that S lies in the span of u, v and w, and "
                    + "Outside(z,u,v,w) says z lies outside it. Cap(S,B,z) means every shift in S "
                    + "has overlap on B at least that of z. The continuation K gives a contradiction "
                    + "for every finite ambient subspace W, every cube shift set D and every family "
                    + "of four-dimensional fibers C indexed by W with occupancy functions a, b and c "
                    + "in Fin 28, when the following conditions hold. D has size s, contains zero, "
                    + "and is closed under negation. Each of u, v and w that belongs to S supplies "
                    + "its corresponding coordinate direction in D. The values of a, b and c are "
                    + "the slice sizes at levels zero, one and two. Each direction d in D has "
                    + "local loss at most q on every fiber along the shift (d,0). The sum of the "
                    + "fiber residues is the size of B modulo 27, the sum of the spreads is at "
                    + "most q, and the sum of the horizontal deficits equals the deficit of S on B.")), Paragraph(Text(
                    "Identify a rank-three span with the ternary cube and adjoin an independent "
                    + "direction. A complementary subspace indexes the affine four-dimensional "
                    + "fibers. Horizontal shifts preserve each of the three cube slices, so "
                    + "their deficits sum across fibers and each directional deficit is bounded "
                    + "by the departing shift deficit. The departing shift cyclically permutes "
                    + "the slices. Its overlap is bounded by the sum of pairwise minima, which "
                    + "makes the slice spread a lower bound for its deficit."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("johnson-ravi-seven-cap-four-fiber"),
                DeclarationHandle.Create(Module + ".seven_exceptional_horizontal_deficit"),
                H("The exceptional seven-shift fiber"),
                StatementSource.FromAuthor(Disp(ExceptionalStatement())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "C is a finite subset of the product of the cube and the ternary field. "
                    + "The slice cardinalities belong to Fin 28. Exceptional(C) means their multiset "
                    + "is {0,3,3} or {24,24,27}. The set D consists of zero and the three opposite "
                    + "coordinate pairs. Horizontal(D) lifts each d in D to (d,0). The cap applies "
                    + "to the loss of every such direction on C.")), Paragraph(Text(
                    "The seven shifts are zero and three opposite coordinate pairs. At "
                    + "occupancies zero, three and three, saturation of the ordinary deficit "
                    + "bound would force both nonempty slices to attain their score bounds. "
                    + "Each saturated slice supports at most one direction, while the cap "
                    + "of four requires overlap in all three directions. Complementing "
                    + "the fiber handles occupancies twenty-four, twenty-four and twenty-seven."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula TransferStatement()
    {
        Formula s = F.Id("s"), shifts = F.Id("S"), b = F.Id("B");
        Formula u = F.Id("u"), v = F.Id("v"), w = F.Id("w"), z = F.Id("z");
        return Seq(Call("card", shifts), Sp, Eq, Sp, s, Sp, Land, Sp,
            D(0), Sp, InMacro, Sp, shifts, Sp, Land, Sp, Call("NegationClosed", shifts), Sp, Land, Sp,
            Call("Independent", u, v, w), Sp, Land, Sp, Call("Horizontal", shifts, u, v, w),
            Sp, Land, Sp, Call("Outside", z, u, v, w), Sp, Land, Sp, Call("Cap", shifts, b, z),
            Sp, Land, Sp, F.Id("K"), Sp, Implies, Sp, F.Id("False"));
    }

    private static Formula ExceptionalStatement()
    {
        Formula c = F.Id("C"), shifts = F.Id("D"), d = F.Id("d");
        Formula size = Call("card", c);
        Formula cap = Seq(Forall, Sp, d, Sp, InMacro, Sp, shifts, Comma, Sp, size,
            Sp, Minus, Sp, Call("Overlap", c, d, D(0)), Sp, Leq, Sp, D(4));
        return Seq(Call("Exceptional", c), Sp, Land, Sp, Open, cap, Close, Sp, Implies, Sp,
            D(2, 6), Sp, Leq, Sp, D(7), size, Sp, Minus, Sp,
            Call("CountTriples", Call("Horizontal", shifts), c));
    }
}
