// S-stage valid/ready pipeline. Every stage is a skid buffer (two slots) and
// transforms the data. One marked token is tracked end to end.
module skid #(parameter W = 8) (
    input clk, iv, it, input [W-1:0] id, input oready,
    output iready, output reg v, t, output reg [W-1:0] d,
    output reg sv, st, output reg [W-1:0] sd);
  initial begin v = 0; t = 0; sv = 0; st = 0; end
  assign iready = !sv;
  always @(posedge clk)
    if (!v || oready) begin
      if (sv) begin v <= 1; t <= st; d <= sd; sv <= 0; st <= 0; end
      else begin v <= iv; t <= iv && it; d <= id; end
    end else if (iv && !sv) begin sv <= 1; st <= it; sd <= id; end
endmodule

module pipe #(parameter N = 3, W = 8, BUG = 0) (
    input clk, iv, mark, oready, input [W-1:0] din);
  reg tb;                   // a marked token is in flight
  reg [W-1:0] td;           // its original data
  initial tb = 0;
  wire [N:0] v, t, rdy;
  wire [W-1:0] d [0:N], want [0:N];
  wire tag = mark && !tb;
  assign v[0] = iv, t[0] = tag, rdy[N] = oready;
  assign d[0] = din, want[0] = td;
  genvar i;
  generate for (i = 0; i < N; i = i + 1) begin : st
    wire sv, stg;
    wire [W-1:0] sd;
    // Stage function: rotate, then add an odd constant.
    wire [W-1:0] f = {d[i][W-2:0], d[i][W-1]} + (2 * i + 1);
    assign want[i+1] = {want[i][W-2:0], want[i][W-1]} + (2 * i + 1);
    skid #(.W(W)) s (.clk(clk), .iv(v[i]), .it(t[i]), .id(f), .oready(rdy[i+1]),
                     .iready(rdy[i]), .v(v[i+1]), .t(t[i+1]), .d(d[i+1]),
                     .sv(sv), .st(stg), .sd(sd));
    always @* begin
      assert (!(v[i+1] && t[i+1]) || d[i+1] == want[i+1]);
      assert (!(sv && stg) || sd == want[i+1]);
    end
  end endgenerate
  wire leave = v[N] && t[N] && (oready || BUG != 0);   // BUG: ignores a stalled sink
  always @(posedge clk)
    if (iv && rdy[0] && tag) begin tb <= 1; td <= din; end
    else if (leave) tb <= 0;
endmodule
