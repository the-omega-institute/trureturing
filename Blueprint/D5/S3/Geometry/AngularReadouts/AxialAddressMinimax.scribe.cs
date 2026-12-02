using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class AxialAddressMinimaxDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much can two axial rotations conceal their difference by changing the distribution of the bilateral gate address?",
        H("Angular error under address calibration drift"),
        Blocks(
            Paragraph(Text("Fix real slopes t and s. Each signal uses the axial unit rotor proportional to (1,t,0,0) or (1,s,0,0). Each labeled address picks two scalar-first trigrams L,R=(1,±1,±1,±1). At that address take the Hamilton product L q conjugate(R). For any nonzero reference direction h, let X be the squared normalized inner product with this transported vector. The click probability is 8(1+3X−4X²)/15. Each route has its own probability law on all 64 labeled addresses. The same reference h is used for the two routes.")),
            Paragraph(Text("Identify (a,b,c,d) with the Mathlib quaternion a+bi+cj+dk. In these coordinates Four.ham is quaternion multiplication and Four.conj is star. For a three-bit address with true for a positive imaginary sign, the unscaled trigram equals twice HurwitzEndpointMoment.unit at those bits. Consequently the two raw gates multiply the unit-gate transport by four. If z is the inner product of the raw transported vector with h and B=(1+t²) times the squared norm of h, then the normalized squared overlap is z²/(16B). At every nonzero h the click function is exactly PairedRouteReference.meter B z. These coordinates let the 64 gate polynomials be evaluated in the proof.")),
            Describe.Lean(DescribeId.Create("axial-address-minimax"),
                DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/AxialAddressMinimax.axial_address_minimax"),
                H("The complete attainable angular tolerances"),
                StatementSource.FromAuthor(Disp(Seq(Begin,Grp(F.Id("aligned")),
                    Amp,F.Id("v"),Open,F.Id("t"),Close,Eq,Frac,Grp(F.Id("t"),Caret,D(2)),Grp(Open,D(1),Plus,F.Id("t"),Caret,D(2),Close,Caret,D(2)),Comma,RowBreak,
                    Amp,Tau,Eq,Frac,Grp(D(4)),Grp(D(3)),Lvert,Sp,F.Id("v"),Open,F.Id("t"),Close,Minus,F.Id("v"),Open,F.Id("s"),Close,Rvert,Comma,RowBreak,
                    Amp,F.Id("A"),Open,F.Id("d"),Comma,F.Id("e"),Close,Sp,Leftrightarrow,Sp,D(0),Le,Sp,F.Id("d"),Sp,Land,Sp,Max,Open,Tau,Minus,F.Id("d"),Comma,D(0),Close,Le,D(5),F.Id("e"),
                    End,Grp(F.Id("aligned"))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A(d,e) means that two nonnegative, unit-mass address distributions exist with total variation at most d and with absolute click-rate difference at most e at every nonzero h. Total variation is half the sum of absolute differences of the 64 weights. Thus the least attainable uniform error for d≥0 is max(τ−d,0)/5. Optimizing over all shared address distributions, the least uniform error is τ/5. Giving all weight to one address can yield a larger error. At d≥τ the two angular functions can coincide. Slopes with the same v already have zero minimum at d=0.")),
                    Paragraph(Text("Subtract the mean response on the four coordinate axes from the mean on the four directions (1,±1,0,0),(0,0,1,±1). For either route the contrast equals 2a/5−2/15−8v/15, where a is the mass of addresses whose six signs multiply to +1. The Hamilton product and the click law give this identity for each of the 64 addresses. Changing the address distribution changes its positive-parity mass by at most the total variation. A uniform error e changes the difference of the two means by at most 2e.")),
                    Paragraph(Text("For attainment assign equal weights within each parity class. A fully uniform address table on both routes bounds the angular difference by τ/5. In the polynomial proof, group the squared reference coordinates into the pairs (0,1) and (2,3). The residual quartic has absolute value at most twice the squared sum of these four squared coordinates. At the matching endpoint choose positive-parity masses (2−4v(s))/3 and (2−4v(t))/3 respectively. The two physical readouts then agree at every h, and the total variation is τ. For 0≤d<τ mix these matching tables into the common uniform tables in the proportion d/τ.")),
                    Paragraph(Text("The one-turn and two-turn rational waist rotors have slopes 144/745 and 65/756. With no drift, the least uniform click-rate difference is 2425135680/331500729121. The corresponding exact-matching drift is five times this number. The model allows arbitrary address probabilities. A height-constrained preparation must additionally realize the selected table. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7341775797"))),
                DescribeRole.Theorem))));
}
