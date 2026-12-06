using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Entropy.CsirmazIngleton;

internal sealed class JournalEquationFourDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Entropy/CsirmazIngleton/JournalEquationFour";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The six-variable journal inequality holds for discrete and almost-entropic profiles.",
        H("Csirmaz journal equation (4)"),
        Blocks(
            Paragraph(Text("The journal row uses S=T+B and has expanded B coefficient k(2^k-1). For k=1 the row is T+3A+B+U. The intermediate Pascal estimate has B coefficient (k-1)2^k+1, so the proof adds the nonnegative term (2^k-k-1)B. The arXiv 2607.16773v1 row uses S=T+A-B and has different coefficients.")),
            Describe.Lean(
                DescribeId.Create("real-mass"),
                DeclarationHandle.Create(Module + ".realMass"),
                H("The real mass of a PMF atom"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A probability mass is finite, so its nonnegative extended real value has a real representative."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entropy-atom"),
                DeclarationHandle.Create(Module + ".entropyAtom"),
                H("A Shannon entropy summand"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Apply negative multiplication by the natural logarithm to the real mass. The zero atom contributes zero."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("discrete-entropy"),
                DeclarationHandle.Create(Module + ".discreteEntropy"),
                H("Entropy of a discrete law"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Sum the Shannon entropy atoms indexed by the sample type. The finite entropy hypotheses ensure the corresponding real series is summable."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("nonempty-coordinate"),
                DeclarationHandle.Create(Module + ".NonemptyCoordinate"),
                H("The 63 nonempty coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Index by the nonempty subsets of the six labels."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("nonempty-coordinates"),
                DeclarationHandle.Create(Module + ".nonemptyCoordinates"),
                H("Restriction to nonempty blocks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Read the profile on this coordinate set. The empty coordinate is prescribed separately."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("finite-entropy-vectors"),
                DeclarationHandle.Create(Module + ".finiteEntropyVectors"),
                H("Finite entropy vectors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite entropy vectors are exactly the scaled restrictions of all normalized finite-law profiles with arbitrary finite alphabets."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("almost-entropic"),
                DeclarationHandle.Create(Module + ".AlmostEntropic"),
                H("The almost-entropic profiles"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The empty value is zero and the remaining coordinates lie in the Euclidean closure of the finite entropy vectors at the chosen scale."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("journal-four-almost-entropic-base"),
                DeclarationHandle.Create(Module + ".journal_four_almostEntropic_base"),
                H("Journal equation (4) on the entropy closure"),
                StatementSource.FromAuthor(Disp(ClosureStatement())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix a depth and a base greater than one. The finite profiles satisfy the row and its linear functional is continuous on the 63 coordinates, so its nonnegative halfspace contains their closure."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("csirmaz-2026-journal-equation-four"),
                    ResolutionKind.Proved,
                    [DeclarationHandle.Create(Module + ".journal_four_discrete")])),
            Describe.Lean(
                DescribeId.Create("discrete-profile"),
                DeclarationHandle.Create(Module + ".discreteProfile"),
                H("Marginal entropies of a discrete law"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each block indexes the coordinates selected in a single joint PMF pushforward."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("finite-marginal-entropy"),
                DeclarationHandle.Create(Module + ".FiniteMarginalEntropy"),
                H("Finite entropy for every marginal"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every block of labels, the real entropy atoms of its marginal PMF form a summable family."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("journal-four-discrete"),
                DeclarationHandle.Create(Module + ".journal_four_discrete"),
                H("Journal equation (4) for discrete laws"),
                StatementSource.FromAuthor(Disp(DiscreteStatement())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Finite coarsenings preserve any prescribed finite set of marginal atoms once their symbols are retained. The summable residual bounds the entropy lost to merging. This gives simultaneous coordinate convergence to the discrete profile, so the same closed halfspace proves the journal row in the chosen base.")))),
            Paragraph(Text("Source: Laszlo Csirmaz, Revisiting the Stability of the Ingleton Inequality: A Tropicalization-Free Approach, Mathematics 14(16), article 3015, section 6, equation (4), DOI 10.3390/math14163015.")))));

    private static Formula V(string name) => F.Id(name);

    private static Formula Reals() => Seq(Mathbb, Grp(V("R")));
    private static Formula Naturals() => Seq(Mathbb, Grp(V("N")));

    private static Formula Grouped(Formula body) => Seq(Open, body, Close);

    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Grouped(Seq(name == "Omega" ? Omega : V(name), Colon, Sp, type)), Comma, Sp,
            Grouped(body));

    private static Formula Given(Formula premise, Formula body) =>
        Seq(Grouped(premise), Sp, Rightarrow, Sp, Grouped(body));

    private static Formula Scale() => Seq(Grouped(Seq(Log, Sp, V("b"))), Caret,
        Grp(Seq(Minus, D(1))));

    private static Formula Depth(Formula profile) =>
        All("k", Naturals(), Given(Seq(D(1), Sp, Le, Sp, V("k")), Call("journalFour", profile, V("k"))));

    private static Formula ClosureStatement()
    {
        var h = V("H");
        return All("b", Reals(), Given(Seq(D(1), Sp, Lt, Sp, V("b")),
            All("H", Call("Profile", V("Original")),
                Given(Call("AlmostEntropic", Scale(), h), Depth(h)))));
    }

    private static Formula DiscreteStatement()
    {
        var p = V("p");
        var f = V("f");
        var profile = Seq(Scale(), Cdot, Call("discreteProfile", p, f));
        var coordinates = Seq(Forall, Sp, V("i"), Colon, V("Original"), Comma, Call("F", V("i")));
        var readout = new Formula.TypeArrow(Omega, Grouped(coordinates));
        var domain = new Formula.TypeArrow(V("Original"), V("Type"));
        return All("Omega", V("Type"), All("F", domain, All("p", Call("PMF", Omega),
            All("f", readout, Given(Call("FiniteMarginalEntropy", p, f),
                All("b", Reals(), Given(Seq(D(1), Sp, Lt, Sp, V("b")), Depth(profile))))))));
    }
}
