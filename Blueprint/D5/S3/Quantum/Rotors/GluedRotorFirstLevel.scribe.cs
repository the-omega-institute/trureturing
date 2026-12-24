using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Rotors;

internal sealed class GluedRotorFirstLevelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Rotors/GluedRotorFirstLevel.";

    private static DocumentBlock.Describe Entry(string id, string declaration, string title, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Definition);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least positive value of a weighted sum of k(k+2) under a parity constraint, and every vector that attains it.",
        H("The first level of glued rotors"),
        Blocks(
            Paragraph(Text(
                "A mode is a vector k of N natural numbers, with N at least 1. Each position i has a real scale a_i > 0, "
                + "and D is any set of vectors of length N over the integers modulo 2. No linear structure on D is assumed.")),
            Entry("glued-rotor-energy", "energy", "Value of a mode",
                "E(k) is the sum over all positions i of a_i k_i (k_i + 2)."),
            Entry("glued-rotor-parity", "parity", "Parity pattern",
                "p(k) is the vector of the residues of the entries of k modulo 2."),
            Entry("glued-rotor-weight", "weight", "Weight of a pattern",
                "w(v) is the sum of the scales a_i over the positions i with v_i = 1."),
            Entry("glued-rotor-lift", "lift", "Pattern as a mode",
                "l(v) is the pattern v read as a vector of natural numbers with entries 0 and 1."),
            Entry("glued-rotor-min-scale", "minScale", "Smallest scale",
                "m is the smallest of the scales a_i."),
            Entry("glued-rotor-positive-levels", "positiveLevels", "Positive levels",
                "W(D) is the set of the positive values E(k) of the modes k with p(k) in D."),
            Entry("glued-rotor-candidates", "candidates", "Candidate levels",
                "C(D) consists of 8m, present only when the zero pattern is in D, and of the values 3w(v) for the nonzero v in D."),
            Describe.Lean(
                DescribeId.Create("glued-rotor-first-level"),
                DeclarationHandle.Create(Prefix + "glued_first_level"),
                H("The least positive level and all its minimisers"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here e is the least element of a set when it belongs to the set and is at most every element of it. "
                        + "The vector 2δ_i has the entry 2 at position i and 0 elsewhere, and |v| is the number of positions with v_i = 1. "
                        + "The first two lines treat one parity pattern at a time. The other lines compare the patterns in D. "
                        + "The set of positive levels has a least element exactly when D is nonempty, and this element is the least candidate.")),
                    Paragraph(Text(
                        "An odd number n has n(n + 2) at least 3, with equality only for n = 1. A nonzero even number has "
                        + "n(n + 2) at least 8, with equality only for n = 2. Summing the first bound over the odd positions "
                        + "gives E(k) at least 3w(p(k)). Equality forces every odd entry to be 1 and every even entry to be 0, because all scales are positive.")),
                    Paragraph(Text(
                        "If all entries are even and some entry k_i is nonzero, that entry alone contributes at least 8a_i, which is at least 8m. "
                        + "Equality forces k_i = 2, a_i = m and all other entries to be 0.")),
                    Paragraph(Text(
                        "Every candidate is therefore a level, and every positive level is at least some candidate. There are finitely many "
                        + "candidates, so a least one exists when D is nonempty. The equality cases identify the modes that attain it. "
                        + "A pattern with at least three ones has 3w(v) at least 9m, which exceeds 8m, so it never attains the minimum when the zero pattern is allowed.")),
                    Paragraph(Text(
                        "The hypotheses are needed. If a scale is 0, the corresponding entry of k can change by multiples of 2 without changing "
                        + "E(k), and the equality case of the first line fails. If the zero pattern is not in D, a pattern with many ones can attain the "
                        + "minimum: for D consisting of one nonzero pattern v the least level is 3w(v).")),
                    Paragraph(Text(
                        "On the unit three-sphere the harmonics of degree k have eigenvalue k(k + 2) for minus the Laplacian (Lehoucq, Weeks, Uzan, "
                        + "Gausmann and Luminet, arXiv:gr-qc/0205009) and are multiplied by (-1)^k under x to -x. When D consists of the "
                        + "patterns orthogonal to a group of sign flips on a product of N such spheres, the numbers E(k) with p(k) in D are therefore the "
                        + "eigenvalues of the sum of the operators -a_i Δ_i on the functions invariant under the group. This spectral reading motivates "
                        + "the constraint and is not formalized here. The theorem is the arithmetic statement above."))),
                DescribeRole.Theorem))));

    private static readonly Formula K = F.Id("k"), V = F.Id("v"), Ee = F.Id("e"), I = F.Id("i"), M = F.Id("m"), Dd = F.Id("D");

    private static Formula Call(string name, Formula arg) => Seq(F.Id(name), Open, arg, Close);

    private static Formula Least(string set) => Seq(Operatorname, Grp(F.Id("least")), Open, Ee, Comma, Sp, Call(set, Dd), Close);

    private static Formula Scale() => Seq(F.Id("a"), Underscore, Grp(I));

    private static Formula TwoAt() => Seq(
        Exists, Sp, I, Comma, Sp, Scale(), Eq, M, Sp, Land, Sp, K, Eq, D(2), DeltaLower, Underscore, Grp(I));

    private static Formula Statement()
    {
        var energy = Call("E", K);
        var parity = Call("p", K);
        var own = Seq(D(3), Call("w", parity));
        var weight = Seq(D(3), Call("w", V));
        var eight = Seq(D(8), M);
        return Disp(new Formula.Aligned([
            Seq(Amp, Forall, Sp, K, Comma, Quad, Sp, own, Sp, Le, Sp, energy, Sp, Land, Sp,
                Open, energy, Eq, own, Sp, Iff, Sp, K, Eq, Call("l", parity), Close, Comma),
            Seq(Amp, Forall, Sp, K, Sp, Neq, Sp, D(0), Comma, Quad, Sp, parity, Eq, D(0), Sp, Rightarrow, Sp,
                eight, Sp, Le, Sp, energy, Sp, Land, Sp,
                Open, energy, Eq, eight, Sp, Iff, Sp, TwoAt(), Close, Comma),
            Seq(Amp, Open, Exists, Sp, Ee, Comma, Sp, Least("W"), Close, Sp, Iff, Sp, Dd, Sp, Neq, Sp, Varnothing, Comma),
            Seq(Amp, Forall, Sp, Ee, Comma, Quad, Sp, Least("W"), Sp, Iff, Sp, Least("C"), Comma),
            Seq(Amp, Forall, Sp, Ee, Comma, Quad, Sp, Least("W"), Sp, Rightarrow, Sp, Forall, Sp, K, Comma, Sp,
                OpenBracket, parity, Sp, InMacro, Sp, Dd, Sp, Land, Sp, energy, Eq, Ee, Sp, Iff),
            Seq(Amp, Quad, Sp, Open, D(0), Sp, InMacro, Sp, Dd, Sp, Land, Sp, eight, Eq, Ee, Sp, Land, Sp, TwoAt(), Close, Sp, Lor, Sp,
                Open, Exists, Sp, V, Sp, InMacro, Sp, Dd, Comma, Sp, V, Sp, Neq, Sp, D(0), Sp, Land, Sp,
                weight, Eq, Ee, Sp, Land, Sp, K, Eq, Call("l", V), Close, CloseBracket, Comma),
            Seq(Amp, Forall, Sp, Ee, Comma, Quad, Sp, Least("W"), Sp, Land, Sp, D(0), Sp, InMacro, Sp, Dd, Sp, Rightarrow, Sp,
                Forall, Sp, V, Sp, InMacro, Sp, Dd, Comma, Sp, D(2), Lt, Lvert, Sp, V, Rvert, Sp, Rightarrow, Sp, Ee, Lt, weight),
        ]));
    }
}
