using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AdditiveTripleSpectrum;

internal sealed class TwoFlatsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/FiniteGeometry/johnson2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Two disjoint affine flats have five classes of ordered difference weights.",
            "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.LinearAlgebra.FiniteDimensional.Lemmas")),
        H("Ordered differences of two disjoint affine flats"),
        Blocks(
            Paragraph(Text("For any natural n, the ambient space V is Fin n → ZMod 3 and has N = 3ⁿ points. "
                + "The weight of a shift a is the number of ordered pairs (x, y) from B with y − x = a. "
                + "Summing those weights over the distinct shifts in A counts the ordered triples (a, x, y) with a + x = y. "
                + "In particular, when A contains zero, every diagonal pair from B contributes.")),
            Definition("coset", "twoFlatCoset", "Affine flat as a finite set",
                "For an offset b in V and a linear subspace U, the finite set of points is the translate b + U."),
            Theorem("coset-membership", "mem_twoFlatCoset", "Membership by subtraction",
                "For every b, x and U, the point x lies in the translated flat exactly when x − b belongs to U."),
            Theorem("disjoint-offsets", "twoFlatCoset_disjoint_iff", "Disjointness for arbitrary offsets",
                "For offsets d and e and directions U and W, the flats d + U and e + W are disjoint exactly when e − d lies outside the direction sum U + W."),
            Definition("normalized-union", "twoFlatUnion", "Normalized union",
                "The finite set is the union of U based at zero and the translate b + W. The disjointness hypotheses in the counting results require b to lie outside U + W."),
            Theorem("normalization", "twoFlat_differenceWeight_normalize", "Normalization preserves each shift weight",
                "For disjoint flats d + U and e + W and every shift a, the weight at a equals the weight at the same a in the normalized union with b = e − d. Translation subtracts d from both entries of each ordered pair. The shift set A can therefore be held fixed."),
            Theorem("cross-cosets", "twoFlat_cross_cosets_disjoint", "The two cross orientations have disjoint cosets",
                "Put S = U + W. For b outside S, the cosets b + S and −b + S are disjoint. In characteristic three their offset difference −2b is b, which is outside S. Each coset is also disjoint from S."),
            Theorem("difference-weight", "twoFlat_differenceWeight", "Four contributions to the ordered difference weight",
                "For b outside S, at each shift the self contributions are |U| on U and |W| on W. The contribution from pairs directed from U to b + W is |U ∩ W| on b + S. The reverse contribution is |U ∩ W| on −b + S. Each contribution is zero outside its stated set, and the four contributions add."),
            Definition("classes", "twoFlatClass", "Five classes of shifts",
                "The class function sends each index in Fin 5 to the finite set in the corresponding row below. The last row is the complement of the union of the first four rows in V."),
            Definition("class-weights", "twoFlatClassWeight", "Weight by class index",
                "The weight function sends each index in Fin 5 to a natural number. Rows retain their indices when their weights agree or their shift sets are empty."),
            Theorem("class-weight", "twoFlatClass_differenceWeight", "Actual weights on the five rows",
                "For b outside S, every member of each row has that row’s weight in the normalized union."),
            Theorem("direction-sum-card", "twoFlat_sum_card", "Cardinality of the direction sum",
                "Write I = U ∩ W, p = |U|, q = |W|, c = |I| and h = |S|. For every pair of directions, h = pq/c by the dimension identity for the sum and intersection. The intersection contains zero, so the natural-number division is exact."),
            Theorem("class-card", "twoFlatClass_card", "Cardinalities of the five rows",
                "For b outside S, the table gives the actual set and weight at each Fin 5 index and the corresponding cardinality. The last capacity counts every shift outside the positive support.",
                WeightTable()),
            Theorem("support-card", "twoFlat_differenceSupport_card", "Exact positive support size",
                "Under the same separation condition, the number of shifts with positive weight is p + q − c + 2h. The zero-weight row has the remaining N − (p + q − c + 2h) shifts."),
            Theorem("union-card", "twoFlatUnion_card", "Size of the disjoint union",
                "For b outside S, the normalized union has p + q points."),
            Theorem("triple-count", "twoFlat_tripleCount_iff", "Spectrum for a fixed union",
                "For b outside S and any natural numbers s and r, a finite set of s shifts gives exactly r ordered triples if and only if there is a function from Fin 5 to the natural numbers whose values are bounded by the row capacities, sum to s and give weighted sum r. The row counts select distinct shifts, including shifts in the zero-weight row."),
            Theorem("example-spectrum", "atMostTwoAffineFlats_example_spectrum", "The spectrum on 27 points",
                "For every natural r, an ordered triple count of r is attainable with |A| = 2 and |B| = 6 in V = (ZMod 3)³, with B one affine flat or a disjoint union of two affine flats of arbitrary offsets, exactly when r belongs to the finite set below.",
                Paragraph(Text("A single flat is impossible because its size is a power of three. The two-flat case forces both directions to have size three. "
                    + "For coordinate vectors e₁, e₂, e₃, choose U generated by e₁ and b = e₃. The parallel case takes W = U. Its five capacities in row order are (3, 0, 0, 6, 18), and the weights are (6, 3, 3, 3, 0). Its two-shift totals are "),
                    Math(Totals(0, 3, 6, 9, 12)), Text(".")),
                Paragraph(Text("The distinct-direction case takes W generated by e₂. The intersection has size one, so the five capacities are "
                    + "(1, 2, 2, 18, 4), and the weights are (6, 3, 3, 1, 0). Its two-shift totals are "),
                    Math(Totals(0, 1, 2, 3, 4, 6, 7, 9)), Text(".")),
                new DocumentBlock.DisplayFormula(F.Disp(Totals(0, 1, 2, 3, 4, 6, 7, 9, 12))),
                Paragraph(Text("The two intersection sizes exhaust the possible line pairs. Both coordinate choices satisfy the required offset separation. The finite calculation in the proof enumerates the class selections of total size two, and normalization applies the result to arbitrary disjoint offsets. This is the case n = 3, s = 2, t = 6 and k = 2 of Johnson and Ravi’s Problem 7.6."))))));

    private static DocumentBlock Definition(string id, string name, string title, string prose) =>
        Node(id, name, title, DescribeRole.Definition, [Paragraph(Text(prose))]);

    private static DocumentBlock Theorem(string id, string name, string title, string prose,
        params DocumentBlock[] details) =>
        Node(id, name, title, DescribeRole.Theorem, [Paragraph(Text(prose)), .. details]);

    private static DocumentBlock Node(string id, string name, string title, DescribeRole role,
        DocumentBlock[] blocks) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source), Blocks(blocks), role);

    private static DocumentBlock WeightTable()
    {
        var u = Id("U");
        var w = Id("W");
        var p = Id("p");
        var q = Id("q");
        var c = Id("c");
        var h = Id("h");
        var cross = F.Seq(F.Open, Id("b"), F.Plus, Id("S"), F.Close, F.Cup,
            F.Open, F.Minus, Id("b"), F.Plus, Id("S"), F.Close);
        var twiceSumSize = F.Seq(Num(2), h);
        var supportSize = F.Seq(p, F.Plus, q, F.Minus, c, F.Plus, twiceSumSize);
        return new DocumentBlock.DisplayFormula(F.Disp(new Formula.Aligned([
            Row(Label("Index"), Label("Shifts"), Label("Weight"), Label("Capacity")),
            Row(Num(0), Id("I"), F.Seq(p, F.Plus, q), c),
            Row(Num(1), F.Seq(u, F.Setminus, F.Sp, w), p, F.Seq(p, F.Minus, c)),
            Row(Num(2), F.Seq(w, F.Setminus, F.Sp, u), q, F.Seq(q, F.Minus, c)),
            Row(Num(3), cross, c, twiceSumSize),
            Row(Num(4), F.Seq(Id("V"), F.Setminus, F.Open, u, F.Cup, F.Sp, w, F.Cup, cross, F.Close),
                Num(0), F.Seq(Id("N"), F.Minus, F.Open, supportSize, F.Close))
        ])));
    }

    private static Formula Row(Formula index, Formula shifts, Formula weight, Formula capacity) =>
        F.Seq(index, F.Amp, F.Quad, F.Sp, shifts, F.Amp, F.Quad, F.Sp, weight,
            F.Amp, F.Quad, F.Sp, capacity);

    private static Formula Label(string value) => F.Seq(F.Text, F.Grp(F.Id(value)));

    private static Formula Totals(params int[] values) =>
        new Formula.SetLiteral([.. values.Select(value => Num(value))]);
}
