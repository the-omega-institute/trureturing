using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AdditiveTripleSpectrum;

internal sealed class TwoFlatParametersDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlatParameters";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Feasible dimensions determine the two-flat additive triple spectrum.",
            "evidence-not-specified-by-formal-manifest"),
        H("The additive triple spectrum for exactly two affine flats"),
        Blocks(
            Paragraph(Text("Let V = (ZMod 3)ⁿ and N = 3ⁿ. This is the exactly two-component case of Johnson and Ravi’s Problem 7.6. "
                + "The triple count uses ordered triples (a, x, y) in A × B × B with a + x = y. Entries may coincide, so if zero lies in A, every diagonal pair from B contributes.")),
            Describe.Lean(DescribeId.Create("feasible-dimensions"),
                DeclarationHandle.Create(Module + ".twoFlat_dimensions_iff"),
                H("Direction and intersection dimensions that admit disjoint flats"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For all natural numbers n, dU, dW and dI, there exist linear subspaces U and W of V and a vector b outside U + W with "
                        + "dim U = dU, dim W = dW and dim(U ∩ W) = dI if and only if dI ≤ min(dU, dW) and dU + dW − dI < n. "
                        + "Subtraction is in the natural numbers. The intersection bound makes the dimension difference exact.")),
                    Paragraph(Text("For arbitrary offsets d and c, disjointness of d + U and c + W is equivalent to c − d lying outside U + W. "
                        + "The strict bound is necessary because dim(U + W) = dU + dW − dI and an outside vector requires a proper subspace. "
                        + "Conversely, write D = dU + dW − dI. Take U spanned by the coordinate vectors in [0, dU) and W by those in [dU − dI, D). "
                        + "Their overlap is [dU − dI, dU), and the coordinate vector at D separates the two flats. "
                        + "The criterion allows zero-dimensional directions and both endpoints of 0 ≤ dI ≤ min(dU, dW). It excludes all pairs when n = 0 and excludes dim(U + W) = n."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exact-two-flat-spectrum"),
                DeclarationHandle.Create(Module + ".twoAffineFlats_tripleCount_iff"),
                H("Attainable counts from the five shift classes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/FiniteGeometry/johnson2026additive")),
                Blocks(
                    Paragraph(Text("For all natural numbers n, s, t and k, there exist offsets d and c in V, linear subspaces U and W of V, "
                        + "and a finite set A of shifts with |A| = s, such that d + U and c + W are disjoint, their union B has |B| = t, "
                        + "and the ordered triple count is k, if and only if the following numerical conditions hold. Here k denotes the triple count.")),
                    Paragraph(Text("There must exist natural numbers dU, dW and dI with dI ≤ min(dU, dW) and dU + dW − dI < n. "
                        + "Put p = 3^dU, q = 3^dW, r = 3^dI and h = 3^(dU + dW − dI). Require p + q = t. "
                        + "There must also exist a function m from Fin 5 to the natural numbers such that each m(i) is at most the capacity at index i, "
                        + "the sum of all five m(i) is s, and the sum of m(i) times its row weight over the five indices is k.")),
                    Paragraph(Text("Translate B by −d and put b = c − d, S = U + W, and I = U ∩ W. The five rows partition V. "
                        + "The two cross cosets are disjoint from S and from each other in characteristic three, and each has h shifts. "
                        + "At a shift in a cross coset, the ordered pairs in its orientation form a translate of the diagonal copy of I, giving weight r. "
                        + "Translation preserves the weight at each shift.")),
                    ShiftTable(),
                    Paragraph(Text("Each row counts distinct selected shifts. A row of capacity zero forces its selection count to be zero. "
                        + "Rows retain their separate indices when weights coincide, including equal direction sizes p = q and cross weight r equal to p or q. "
                        + "The last capacity uses natural subtraction and can be zero. The positive support has p + q − r + 2h shifts, which is at most N.")),
                    Paragraph(Text("Any realizing pair of flats supplies the dimensions and the five selection counts. Conversely, feasible dimensions give coordinate directions and a separating offset. "
                        + "Take offsets 0 and b and choose exactly m(i) shifts from each row to obtain A.")),
                    Paragraph(Text("Feasible t is at least two since both flats are nonempty. For feasible t, the empty shift set gives k = 0 at s = 0, "
                        + "and the full shift set gives k = t² at s = N. At s > N the choice of shifts is impossible. "
                        + "For any fixed feasible dimension triple, k = 0 occurs exactly when s fits in the last row."))),
                DescribeRole.Theorem))));

    private static DocumentBlock ShiftTable()
    {
        var u = Id("U");
        var w = Id("W");
        var p = Id("p");
        var q = Id("q");
        var r = Id("r");
        var b = Id("b");
        var sum = Id("S");
        var cross = F.Seq(F.Open, b, F.Plus, sum, F.Close, F.Cup,
            F.Open, F.Minus, b, F.Plus, sum, F.Close);
        var crossCapacity = F.Seq(Num(2), Id("h"));
        var supportSize = F.Seq(p, F.Plus, q, F.Minus, r, F.Plus, crossCapacity);
        return new DocumentBlock.DisplayFormula(F.Disp(new Formula.Aligned([
            Row(Label("Index"), Label("Shifts"), Label("Weight"), Label("Capacity")),
            Row(Num(0), Id("I"), F.Seq(p, F.Plus, q), r),
            Row(Num(1), F.Seq(u, F.Setminus, F.Sp, w), p, F.Seq(p, F.Minus, r)),
            Row(Num(2), F.Seq(w, F.Setminus, F.Sp, u), q, F.Seq(q, F.Minus, r)),
            Row(Num(3), cross, r, crossCapacity),
            Row(Num(4), F.Seq(Id("V"), F.Setminus, F.Open, u, F.Cup, F.Sp, w, F.Cup, cross, F.Close),
                Num(0), F.Seq(Id("N"), F.Minus, F.Open, supportSize, F.Close))
        ])));
    }

    private static Formula Row(Formula index, Formula shifts, Formula weight, Formula capacity) =>
        F.Seq(index, F.Amp, F.Quad, F.Sp, shifts, F.Amp, F.Quad, F.Sp, weight, F.Amp, F.Quad, F.Sp, capacity);

    private static Formula Label(string value) => F.Seq(F.Text, F.Grp(F.Id(value)));
}
