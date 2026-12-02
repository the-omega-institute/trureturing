using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class RetentionRiskCrossingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which probabilities of retaining a hidden height reverse the ranking of two preparations in a finite pulse experiment?",
        H("A finite retain-or-refresh crossing from block moments"),
        Blocks(
            Paragraph(Text("Consider n+1 pulses, with a fresh address at each pulse. A boundary retains the hidden height with probability r and otherwise refreshes the height independently. Given a height, the address is ambiguous with probability a. Each preparation supplies moments m(j) or v(j) of a. In an independent block of j pulses the ambiguity probability is its jth moment. The formal statement permits arbitrary real moment profiles. The probability interpretation uses moments of actual preparations.")),
            Paragraph(Text("A retention pattern determines a composition c of n+1, an ordered list of positive block lengths. Let b be the number of blocks, k=n+1−b the number of retained boundaries, and w(c) the product of m over the blocks minus the product of v. Write g(r) for the sum of w(c) times rᵏ(1−r)ⁿ⁻ᵏ over all compositions. The odds polynomial P(z) sums w(c)zᵏ over the same patterns, combining equal powers. Its sign variations count the changes between successive nonzero coefficients.")),
            Describe.Lean(DescribeId.Create("retention-crossing"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/RetentionRiskCrossing.retention_crossing"),
                H("Odds factorization and the unique bracketed reversal"),
                StatementSource.FromAuthor(Disp(Seq(
                    Begin, Grp(F.Id("aligned")),
                    Amp, F.Id("r"), Lt, D(1), Rightarrow, Sp,
                    F.Id("g"), Open, F.Id("r"), Close, Eq, Open, D(1), Minus, F.Id("r"), Close, Caret, Grp(F.Id("n")),
                    F.Id("P"), Open, Frac, Grp(F.Id("r")), Grp(D(1),Minus,F.Id("r")), Close, RowBreak,
                    Amp, D(0), Lt, F.Id("l"), Lt, F.Id("h"), Lt, D(1), Comma, Quad, Operatorname,
                    Grp(F.Id("var")), Open, F.Id("P"), Close, Leq, D(1), Comma, Quad, Sp,
                    F.Id("g"), Open, F.Id("l"), Close, Gt, D(0), Gt, F.Id("g"), Open, F.Id("h"), Close, RowBreak,
                    Amp, Rightarrow, Sp, Exists, Sp, F.Id("t"), InMacro, Sp, Open, F.Id("l"), Comma, F.Id("h"), Close,
                    Quad, Sp, F.Id("g"), Open, F.Id("t"), Close, Eq, D(0), Comma, RowBreak,
                    Amp, Forall, Sp, F.Id("u"), InMacro, Sp, Open, D(0), Comma, D(1), Close, Quad, Sp,
                    Open, F.Id("g"), Open, F.Id("u"), Close, Eq, D(0), Leftrightarrow, Sp, F.Id("u"), Eq, F.Id("t"), Close,
                    Comma, RowBreak,
                    Amp, D(0), Lt, F.Id("u"), Lt, F.Id("t"), Rightarrow, Sp, F.Id("g"), Open, F.Id("u"), Close, Gt, D(0),
                    Comma, Quad, Sp, F.Id("t"), Lt, F.Id("u"), Lt, D(1), Rightarrow, Sp,
                    F.Id("g"), Open, F.Id("u"), Close, Lt, D(0), End, Grp(F.Id("aligned"))))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Factor (1−r)ⁿ from the composition sum. The remaining monomials are evaluated at the odds r/(1−r). Descartes' rule bounds the number of positive polynomial roots, counted with multiplicity, by the coefficient variation. Opposite strict signs at l and h force an interior zero by continuity. The odds increase strictly on the physical interval, giving uniqueness. Continuity also places the entire left interval on the positive side and the right interval on the negative side.")),
                    Paragraph(Text("For three pulses take one preparation with ambiguity 1/6 or 5/6 with equal probability. The other has ambiguity 1/4 with probability 5/8 and 11/12 with probability 3/8. Both means are 1/2. The second-moment difference is 1/144 and the third-moment difference is −1/144. The resulting gap is r(1−2r)/144. Independent rational calculation gives the crossing at 1/2.")),
                    Paragraph(Text("In the waist-route experiment g is twice the difference of equal-prior minimax errors. Its five-node and continuous preparations supply numerical moment brackets. The comparison for ten pulses uses positive and negative endpoint values near 0.922934 and 0.922935. The underlying zero-window, quadrature and coefficient estimates are supplied by the experimental source. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7335593272"))),
                DescribeRole.Theorem))));
}
